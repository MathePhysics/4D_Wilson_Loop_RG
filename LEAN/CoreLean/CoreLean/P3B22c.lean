module

public import CoreLean.P3B22b
public import CoreLean.CurrentRemainder

@[expose] public section

/-! # `lem:layer-pair`(i), P3B22c: the current of `𝐔^Y` at the bonds of `Y^{∼-1}`

`J(𝐔^Y) = J(U₀) + D^*_{U₀}D_{U₀}𝓗 + 𝐅(U₀, 𝓗)` (`eq:current-expansion`). At a bond `b` of `Y^{∼-1}` with the unit
`a = bondUnit`: `a³‖J(U₀)(b)‖ ≤ B₃ε₁` (P3B16) and `a³‖(D^*D𝓗)(b)‖ ≤ ρ = C_mm‖B‖_∞` (P3B22b, `a ≤ ℓ`). The sites of the
star of `b` are within `a₀` of an end, with units at least `a/L` (P3B22a); there `‖𝓗‖ ≤ Lρ/a`, `‖∇𝓗‖ ≤ L²ρ/a²`, and
the plaquettes of `U₀` are at most `L²B₃ε₁(a₀/a)²` (the domain `j - 1` of `𝖲_Y`, `j` the scale of `a`). So
`eq:current-remainder` (`current_remainder`) gives `a³‖𝐅(U₀, 𝓗)(b)‖ ≤ 512N((L + L²)L²ρ(ρ + B₃ε₁) + L³ρ³)`.
* `remainder_alg`, `layerPair_critical_current`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies
open SupportCont (Six)

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The algebra of the remainder. -/
theorem remainder_alg {a a0 L ρ β : ℝ} (ha0 : 0 < a0) (ha : a0 ≤ a) (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) :
    a ^ 3 * ((L * ρ / a + a0 * (L ^ 2 * ρ / a ^ 2)) * (L ^ 2 * ρ / a ^ 2 + (a0⁻¹) ^ 2 * (L ^ 2 * β * (a0 / a) ^ 2)) +
      (L * ρ / a) ^ 3) ≤ (L + L ^ 2) * L ^ 2 * ρ * (ρ + β) + L ^ 3 * ρ ^ 3 := by
  have hapos : 0 < a := lt_of_lt_of_le ha0 ha
  have e2 : (a0⁻¹) ^ 2 * (L ^ 2 * β * (a0 / a) ^ 2) = L ^ 2 * β / a ^ 2 := by
    field_simp
  rw [e2]
  have h1 : a0 * (L ^ 2 * ρ / a ^ 2) ≤ L ^ 2 * ρ / a := by
    have hc : 0 ≤ L ^ 2 * ρ := by positivity
    have e : a0 * (L ^ 2 * ρ / a ^ 2) = (a0 / a) * (L ^ 2 * ρ / a) := by field_simp
    rw [e]
    have h01 : a0 / a ≤ 1 := (div_le_one hapos).2 ha
    have hq : 0 ≤ L ^ 2 * ρ / a := by positivity
    nlinarith
  have hF1 : L * ρ / a + a0 * (L ^ 2 * ρ / a ^ 2) ≤ (L + L ^ 2) * ρ / a := by
    have : (L + L ^ 2) * ρ / a = L * ρ / a + L ^ 2 * ρ / a := by ring
    linarith
  have hF2 : 0 ≤ L ^ 2 * ρ / a ^ 2 + L ^ 2 * β / a ^ 2 := by positivity
  have hF1' : 0 ≤ L * ρ / a + a0 * (L ^ 2 * ρ / a ^ 2) := by positivity
  calc a ^ 3 * ((L * ρ / a + a0 * (L ^ 2 * ρ / a ^ 2)) * (L ^ 2 * ρ / a ^ 2 + L ^ 2 * β / a ^ 2) + (L * ρ / a) ^ 3)
      ≤ a ^ 3 * (((L + L ^ 2) * ρ / a) * (L ^ 2 * ρ / a ^ 2 + L ^ 2 * β / a ^ 2) + (L * ρ / a) ^ 3) := by
        gcongr
    _ = (L + L ^ 2) * L ^ 2 * ρ * (ρ + β) + L ^ 3 * ρ ^ 3 := by
        field_simp

/-- The bound of the current of a moved configuration from the bounds on the star of a bond (`eq:current-expansion`,
`eq:current-remainder`), in the form used for `𝐔^Y`. -/
theorem moved_current_bound {G : GaugeGroup N} {n : ℕ} [NeZero n] (hG : G.LieInput) {a0 a L ρ β : ℝ}
    (ha0 : 0 < a0) (ha : a0 ≤ a) (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hhs : L ^ 2 * β ≤ 1 / (48 * Real.sqrt N)) (hm0s : L * ρ ≤ 1 / (48 * Real.sqrt N))
    (U : Config N n) (hU : ∀ μ x, U μ x ∈ G.complexified) (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (μ : Fin 4) (x : Site n)
    (hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      hs (((plaq U ν μ y : Matˣ) : Mat) - 1) ≤ L ^ 2 * β * (a0 / a) ^ 2)
    (hAm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖A ν y‖ ≤ L * ρ / a ∧ ‖A μ y‖ ≤ L * ρ / a ∧ ‖A μ (y + unit n ν)‖ ≤ L * ρ / a ∧
        ‖A ν (y + unit n μ)‖ ≤ L * ρ / a)
    (hTr : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)), ∀ Z : Mat,
      ‖Ad (U ν y) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖)
    (hV : ∀ ν, ν ≠ μ → ∀ Z : Mat, ‖Ad (U.val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖)
    (hDm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit n ν} : Finset (Site n)),
      ‖Dfw ((a0 : ℝ) : ℂ) U ν (A μ) y‖ ≤ L ^ 2 * ρ / a ^ 2 ∧ ‖Dfw ((a0 : ℝ) : ℂ) U μ (A ν) y‖ ≤ L ^ 2 * ρ / a ^ 2)
    (hDν : ∀ ν, ν ≠ μ → ‖Dfw ((a0 : ℝ) : ℂ) U ν (A ν) (x - unit n ν)‖ ≤ L ^ 2 * ρ / a ^ 2)
    (hcur0 : a ^ 3 * ‖current ((a0 : ℝ) : ℂ) hG U μ x‖ ≤ β)
    (hDs : a ^ 3 * ‖Ds2 ((a0 : ℝ) : ℂ) U (D1 ((a0 : ℝ) : ℂ) U A) μ x‖ ≤ ρ) :
    a ^ 3 * ‖current ((a0 : ℝ) : ℂ) hG (expMul ((a0 : ℝ) : ℂ) A U) μ x‖ ≤
      β + ρ + 512 * N * ((L + L ^ 2) * L ^ 2 * ρ * (ρ + β) + L ^ 3 * ρ ^ 3) := by
  have hapos : 0 < a := lt_of_lt_of_le ha0 ha
  have hne : ((a0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hnorma : ‖((a0 : ℝ) : ℂ)‖ = a0 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have hm0n : 0 ≤ L * ρ / a := by positivity
  have hm1n : 0 ≤ L ^ 2 * ρ / a ^ 2 := by positivity
  have hrat1 : a0 / a ≤ 1 := (div_le_one hapos).2 ha
  have ha01 : (a0 / a) ^ 2 ≤ 1 := by
    have : 0 ≤ a0 / a := by positivity
    nlinarith
  have hhh : L ^ 2 * β * (a0 / a) ^ 2 ≤ 1 / (48 * Real.sqrt N) :=
    (mul_le_of_le_one_right (by positivity) ha01).trans hhs
  have hηm : ‖((a0 : ℝ) : ℂ)‖ * (L * ρ / a) ≤ 1 / (48 * Real.sqrt N) := by
    rw [hnorma]
    have e : a0 * (L * ρ / a) = (a0 / a) * (L * ρ) := by field_simp
    rw [e]
    have : 0 ≤ L * ρ := by positivity
    exact (mul_le_of_le_one_left this hrat1).trans hm0s
  have R := current_remainder ((a0 : ℝ) : ℂ) hG hne U hU A hA μ x hm0n hm1n hhh hηm hP hAm hTr hV hDm hDν
  rw [hnorma] at R
  have halg := remainder_alg ha0 ha hL hρ hβ
  have hsplit : current ((a0 : ℝ) : ℂ) hG (expMul ((a0 : ℝ) : ℂ) A U) μ x =
      (current ((a0 : ℝ) : ℂ) hG (expMul ((a0 : ℝ) : ℂ) A U) μ x - current ((a0 : ℝ) : ℂ) hG U μ x -
        Ds2 ((a0 : ℝ) : ℂ) U (D1 ((a0 : ℝ) : ℂ) U A) μ x) + current ((a0 : ℝ) : ℂ) hG U μ x +
        Ds2 ((a0 : ℝ) : ℂ) U (D1 ((a0 : ℝ) : ℂ) U A) μ x := by abel
  set X := current ((a0 : ℝ) : ℂ) hG (expMul ((a0 : ℝ) : ℂ) A U) μ x - current ((a0 : ℝ) : ℂ) hG U μ x -
        Ds2 ((a0 : ℝ) : ℂ) U (D1 ((a0 : ℝ) : ℂ) U A) μ x with hX
  have htri : ‖current ((a0 : ℝ) : ℂ) hG (expMul ((a0 : ℝ) : ℂ) A U) μ x‖ ≤
      ‖X‖ + ‖current ((a0 : ℝ) : ℂ) hG U μ x‖ + ‖Ds2 ((a0 : ℝ) : ℂ) U (D1 ((a0 : ℝ) : ℂ) U A) μ x‖ := by
    rw [hsplit]
    exact norm_add₃_le
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have hN0 : (0 : ℝ) ≤ 512 * N := by positivity
  have hR3 : a ^ 3 * ‖X‖ ≤ 512 * N * ((L + L ^ 2) * L ^ 2 * ρ * (ρ + β) + L ^ 3 * ρ ^ 3) := by
    calc a ^ 3 * ‖X‖ ≤ a ^ 3 * (512 * N * ((L * ρ / a + a0 * (L ^ 2 * ρ / a ^ 2)) *
          (L ^ 2 * ρ / a ^ 2 + a0⁻¹ ^ 2 * (L ^ 2 * β * (a0 / a) ^ 2)) + (L * ρ / a) ^ 3)) :=
          mul_le_mul_of_nonneg_left R ha3
      _ = 512 * N * (a ^ 3 * ((L * ρ / a + a0 * (L ^ 2 * ρ / a ^ 2)) *
          (L ^ 2 * ρ / a ^ 2 + a0⁻¹ ^ 2 * (L ^ 2 * β * (a0 / a) ^ 2)) + (L * ρ / a) ^ 3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left halg hN0
  have h1 := mul_le_mul_of_nonneg_left htri ha3
  have e : a ^ 3 * (‖X‖ + ‖current ((a0 : ℝ) : ℂ) hG U μ x‖ +
      ‖Ds2 ((a0 : ℝ) : ℂ) U (D1 ((a0 : ℝ) : ℂ) U A) μ x‖) = a ^ 3 * ‖X‖ +
      a ^ 3 * ‖current ((a0 : ℝ) : ℂ) hG U μ x‖ + a ^ 3 * ‖Ds2 ((a0 : ℝ) : ℂ) U (D1 ((a0 : ℝ) : ℂ) U A) μ x‖ := by
    ring
  rw [e] at h1
  linarith

/-- The distances of the sites of the star of a bond to its ends. -/
theorem star_dists (T : SeqDom) (x : Site (SequenceAverages.N0 T)) (μ ν : Fin 4) :
    dist (T.ef (x + unit _ ν + unit _ μ)) (T.ef (x + unit _ μ)) ≤ a0 T ∧
    dist (T.ef (x - unit _ ν + unit _ μ)) (T.ef (x + unit _ μ)) ≤ a0 T ∧
    dist (T.ef (x - unit _ ν + unit _ ν)) (T.ef x) ≤ a0 T ∧
    dist (T.ef (x - unit _ ν + unit _ ν + unit _ μ)) (T.ef (x + unit _ μ)) ≤ a0 T := by
  have ha := (a0_pos T).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_right_comm]; exact support_neighbor_dist T _ ν
  · have h := support_neighbor_dist T (x + unit _ μ - unit _ ν) ν
    rw [sub_add_cancel, dist_comm] at h
    rw [show x - unit _ ν + unit _ μ = x + unit _ μ - unit _ ν by abel]; exact h
  · rw [sub_add_cancel, dist_self]; exact ha
  · rw [sub_add_cancel, dist_self]; exact ha

theorem mem_pair_finset (T : SeqDom) {x y : Site (SequenceAverages.N0 T)} {ν : Fin 4}
    (hy : y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 T)))) : y = x ∨ y = x - unit _ ν := by
  simpa using hy

/-- **The current of `𝐔^Y` on `Y^{∼-1}`** (see the module documentation). -/
theorem layerPair_critical_current (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (S : SeqDom) (n : ℕ)
    (Q : PairSetting hG S) (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y Ys : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    let Ym1 := SeqDom.ef TY ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys)
    2 * TY.L ≤ TY.R * TY.L ^ TY.mM →
    ∀ (U V : SupportedConfig TY Yf N) (d : SupportChart hG SY Q.P Q.m₁_le Ys U V) {ε₁ : ℝ},
      RetainedSupportedMinimalOrbitAt hG TY Yf (supportData hG SY Q.P Q.m₁_le Ys U) Q.P.aV0 (Q.P.B₃ * ε₁) →
      (∀ c, supportDeviation hG SY Q.P Q.m₁_le Ys U V c ∈ G.lieC) →
      0 ≤ Q.P.B₃ * ε₁ → (S.L : ℝ) ^ 2 * (Q.P.B₃ * ε₁) ≤ 1 / (48 * Real.sqrt N) →
      (S.L : ℝ) * (Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖) ≤ 1 / (48 * Real.sqrt N) →
      ∀ μ x, x ∈ bondsOf Ym1 μ → Six (PlaqIn Yf) μ x →
        bondUnit S μ x ^ 3 * ‖current (aC TY) hG d.critical μ x‖ ≤
          Q.P.B₃ * ε₁ + Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖ +
            512 * N * (((S.L : ℝ) + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ 2 *
              (Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖) *
              (Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖ + Q.P.B₃ * ε₁) +
              (S.L : ℝ) ^ 3 * (Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖) ^ 3) := by
  intro SY TY Yf Ym1 hRM U V d ε₁ hOrbit hBlie hβ0 hhs hm0s μ x hx hSix
  set ρ := Q.P.Cmm * ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖ with hρdef
  set β := Q.P.B₃ * ε₁ with hβdef
  let U₀ : Config N (SequenceAverages.N0 S) := supportedConfigValue TY Yf d.U₀
  let A := d.field
  have hCmm : 0 ≤ Q.P.Cmm := Q.P.B₆_nonneg.trans Q.P.B₆_le
  have hρ0 : 0 ≤ ρ := by positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h00 : S.mM = 0 := by omega
    rw [h00, pow_zero] at hM
    have : 0 < S.L ^ Q.mc := pow_pos S.Lpos _
    nlinarith
  have hLpos : (0 : ℝ) < S.L := by linarith
  have ha0 := SequenceAverages.a0_pos S
  -- `U₀` is a gauge field
  have hcrit : SupportedCriticalField TY hG Yf d.U₀ := by
    obtain ⟨-, -, -, -, hc⟩ := hOrbit
    exact hc d.U₀ d.minimal
  have hreg := hOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn) d.U₀ d.minimal.1
    d.minimal.2.1 hcrit
  have hU0 : LatticeKappa.IsGField G U₀ := by
    intro ρ' z
    change supportedConfigValue TY Yf d.U₀ ρ' z ∈ G.carrier
    unfold supportedConfigValue
    split_ifs
    · exact hreg.1 _
    · exact G.carrier.one_mem
  obtain ⟨hlie, hFB⟩ := chart_field_bounds d hBlie
  -- the unit of the bond and the units of the star
  set a := bondUnit S μ x with hadef
  have hsc0 := sc_eq_of_tildeNeg S n Q hn hS2 h27 hmc hM Y x hx.1.1
  have hsc1 : TY.toDomSeq.sc (x + unit (SequenceAverages.N0 TY) μ) =
      S.toDomSeq.sc (x + unit (SequenceAverages.N0 TY) μ) :=
    sc_eq_of_tildeNeg S n Q hn hS2 h27 hmc hM Y _ hx.2.1
  have hvbx : vectorBlockSpacing TY x = vectorBlockSpacing S x := by
    unfold vectorBlockSpacing; rw [hsc0]; rfl
  have hvbx1 : vectorBlockSpacing TY (x + unit _ μ) = vectorBlockSpacing S (x + unit _ μ) := by
    unfold vectorBlockSpacing; rw [hsc1]; rfl
  have hax : a ≤ vectorBlockSpacing TY x := hvbx ▸ min_le_left _ _
  have hax1 : a ≤ vectorBlockSpacing TY (x + unit _ μ) := hvbx1 ▸ min_le_right _ _
  have ha0a : a0 S ≤ a := le_min (CoreLean.RetainedGauge.a0_le_correctionSpacing S _) (CoreLean.RetainedGauge.a0_le_correctionSpacing S _)
  have hapos : 0 < a := lt_of_lt_of_le ha0 ha0a
  have hnear (z : Site (SequenceAverages.N0 S))
      (hz : dist (S.ef z) (S.ef x) ≤ a0 S ∨ dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S) :
      a ≤ S.L * vectorBlockSpacing TY z := by
    rcases hz with hz | hz
    · exact hax.trans (vectorBlockSpacing_ge_of_near TY hRM x z hz)
    · exact hax1.trans (vectorBlockSpacing_ge_of_near TY hRM _ z hz)
  have hnb (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y + unit _ ν)) (S.ef y) ≤ a0 S :=
    support_neighbor_dist S y ν
  have hnb' (y : Site (SequenceAverages.N0 S)) (ν : Fin 4) : dist (S.ef (y - unit _ ν)) (S.ef y) ≤ a0 S := by
    have h := support_neighbor_dist S (y - unit _ ν) ν
    rw [sub_add_cancel, dist_comm] at h
    exact h
  have hself (y : Site (SequenceAverages.N0 S)) : dist (S.ef y) (S.ef y) ≤ a0 S := by
    rw [dist_self]; exact ha0.le
  -- the bounds `m₀`, `m₁` of the form at the sites near the bond
  let m₀ := S.L * ρ / a
  let m₁ := (S.L : ℝ) ^ 2 * ρ / a ^ 2
  have hm₀ (z : Site (SequenceAverages.N0 S))
      (hz : dist (S.ef z) (S.ef x) ≤ a0 S ∨ dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S) (i : Fin 4) :
      ‖A i z‖ ≤ m₀ := by
    have h1 := (hFB z i i).1
    have h2 := hnear z hz
    rw [le_div_iff₀ hapos]
    calc ‖A i z‖ * a ≤ ‖A i z‖ * (S.L * vectorBlockSpacing TY z) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = S.L * (vectorBlockSpacing TY z * ‖A i z‖) := by ring
      _ ≤ S.L * ρ := mul_le_mul_of_nonneg_left h1 hLpos.le
  have hm₁ (z : Site (SequenceAverages.N0 S))
      (hz : dist (S.ef z) (S.ef x) ≤ a0 S ∨ dist (S.ef z) (S.ef (x + unit _ μ)) ≤ a0 S) (i ν : Fin 4) :
      ‖Dfw (aC TY) U₀ ν (A i) z‖ ≤ m₁ := by
    have h1 := (hFB z i ν).2.1
    have h2 := hnear z hz
    have h2' : a ^ 2 ≤ (S.L : ℝ) ^ 2 * vectorBlockSpacing TY z ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hapos.le h2 2
    rw [le_div_iff₀ (by positivity)]
    calc ‖Dfw (aC TY) U₀ ν (A i) z‖ * a ^ 2
        ≤ ‖Dfw (aC TY) U₀ ν (A i) z‖ * ((S.L : ℝ) ^ 2 * vectorBlockSpacing TY z ^ 2) :=
          mul_le_mul_of_nonneg_left h2' (norm_nonneg _)
      _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing TY z ^ 2 * ‖Dfw (aC TY) U₀ ν (A i) z‖) := by ring
      _ ≤ (S.L : ℝ) ^ 2 * ρ := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the plaquettes of `U₀` near the bond
  let hgt := (S.L : ℝ) ^ 2 * β * (a0 S / a) ^ 2
  obtain ⟨jb, hjb⟩ : ∃ jb, jb = min (S.toDomSeq.sc x) (S.toDomSeq.sc (x + unit _ μ)) := ⟨_, rfl⟩
  have hL1' : (1 : ℝ) ≤ S.L := hL1
  have hmono : Monotone (fun j : ℕ => a0 S * (S.L : ℝ) ^ j) := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1' hab) ha0.le
  have hajb : a = a0 S * (S.L : ℝ) ^ jb := by
    rw [hadef, hjb]
    unfold bondUnit vectorBlockSpacing
    rw [← hmono.map_min]
    rfl
  have hplaq (y : Site (SequenceAverages.N0 S)) (ν : Fin 4)
      (hc : ∀ c : Site (SequenceAverages.N0 S), (c = y ∨ c = y + unit _ ν ∨ c = y + unit _ μ ∨
        c = y + unit _ ν + unit _ μ) →
        (dist (S.ef c) (S.ef x) ≤ a0 S ∨ dist (S.ef c) (S.ef (x + unit _ μ)) ≤ a0 S))
      (hYp : PlaqIn Yf ν μ y) :
      hs (((plaq U₀ ν μ y : Matˣ) : Mat) - 1) ≤ hgt := by
    let j := jb - 1
    have hcj (c : Site (SequenceAverages.N0 S)) (hcc : dist (S.ef c) (S.ef x) ≤ a0 S ∨
        dist (S.ef c) (S.ef (x + unit _ μ)) ≤ a0 S) (hcY : c ∈ Yf) : c ∈ Yf ∩ TY.toDomSeq.Ω j := by
      refine ⟨hcY, ?_⟩
      · refine (TY.toDomSeq.mem_iff c j).2 ?_
        rcases hcc with h | h
        · have := sc_le_succ_of_near TY hRM x c h
          rw [hsc0] at this
          have : jb ≤ S.toDomSeq.sc x := hjb ▸ min_le_left _ _
          omega
        · have h3 := sc_le_succ_of_near TY hRM _ c h
          have h4 : S.toDomSeq.sc (x + unit (SequenceAverages.N0 TY) μ) ≤ TY.toDomSeq.sc c + 1 :=
            hsc1.symm.le.trans h3
          have h5 : jb ≤ S.toDomSeq.sc (x + unit (SequenceAverages.N0 TY) μ) := hjb ▸ min_le_right _ _
          omega
    have hk : j ≤ TY.k := by
      have h1 : jb ≤ S.toDomSeq.sc x := hjb ▸ min_le_left _ _
      have h2 : S.toDomSeq.sc x ≤ S.k := S.toDomSeq.sc_le x
      show jb - 1 ≤ S.k
      omega
    have hPI : PlaqIn (Yf ∩ TY.toDomSeq.Ω j) ν μ y :=
      ⟨hcj _ (hc _ (Or.inl rfl)) hYp.1, hcj _ (hc _ (Or.inr (Or.inl rfl))) hYp.2.1,
        hcj _ (hc _ (Or.inr (Or.inr (Or.inl rfl)))) hYp.2.2.1, hcj _ (hc _ (Or.inr (Or.inr (Or.inr rfl)))) hYp.2.2.2⟩
    have hb := (hreg.2 j hk).1 ν μ y hPI
    refine hb.trans ?_
    -- `(a₀/a_j)² ≤ L²(a₀/a)²`
    have hspj : sp TY.L TY.k j = a0 S * (S.L : ℝ) ^ j := by
      change sp S.L S.k j = _; simp only [Lattices.sp, a0]; ring
    have hrat : (a0 TY / sp TY.L TY.k j) ^ 2 ≤ (S.L : ℝ) ^ 2 * (a0 S / a) ^ 2 := by
      change (a0 S / sp TY.L TY.k j) ^ 2 ≤ _
      rw [hspj, hajb]
      have hjb' : jb ≤ j + 1 := by omega
      have hp : (S.L : ℝ) ^ jb ≤ (S.L : ℝ) ^ j * S.L := by rw [← pow_succ]; exact pow_le_pow_right₀ hL1' hjb'
      have hpj : 0 < (S.L : ℝ) ^ j := pow_pos hLpos _
      have hpjb : 0 < (S.L : ℝ) ^ jb := pow_pos hLpos _
      have e1 : a0 S / (a0 S * (S.L : ℝ) ^ j) = ((S.L : ℝ) ^ j)⁻¹ := by field_simp
      have e2 : a0 S / (a0 S * (S.L : ℝ) ^ jb) = ((S.L : ℝ) ^ jb)⁻¹ := by field_simp
      rw [e1, e2, inv_pow, inv_pow]
      have hsq : ((S.L : ℝ) ^ jb) ^ 2 ≤ ((S.L : ℝ) ^ j) ^ 2 * (S.L : ℝ) ^ 2 := by
        calc ((S.L : ℝ) ^ jb) ^ 2 ≤ ((S.L : ℝ) ^ j * S.L) ^ 2 := pow_le_pow_left₀ hpjb.le hp 2
          _ = ((S.L : ℝ) ^ j) ^ 2 * (S.L : ℝ) ^ 2 := by ring
      have key : ((S.L : ℝ) ^ jb) ^ 2 / (S.L : ℝ) ^ 2 ≤ ((S.L : ℝ) ^ j) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; exact hsq
      calc (((S.L : ℝ) ^ j) ^ 2)⁻¹ ≤ (((S.L : ℝ) ^ jb) ^ 2 / (S.L : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) key
        _ = (S.L : ℝ) ^ 2 * (((S.L : ℝ) ^ jb) ^ 2)⁻¹ := by field_simp
    calc β * (a0 TY / sp TY.L TY.k j) ^ 2 ≤ β * ((S.L : ℝ) ^ 2 * (a0 S / a) ^ 2) :=
          mul_le_mul_of_nonneg_left hrat hβ0
      _ = hgt := by ring
  -- the hypotheses of `current_remainder`
  have hU0c : ∀ ρ' z, U₀ ρ' z ∈ G.complexified := fun ρ' z =>
    AverageHolo.carrier_le_complexified G hGc hconn (hU0 ρ' z)
  have hmem (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (hy : y ∈ ({x, x - unit _ ν} : Finset _)) :
      y = x ∨ y = x - unit _ ν := by
    exact mem_pair_finset S hy
  have hnxν (ν : Fin 4) : dist (S.ef (x + unit _ ν + unit _ μ)) (S.ef (x + unit _ μ)) ≤ a0 S := by
    exact (star_dists S x μ ν).1
  have hnxνμ (ν : Fin 4) : dist (S.ef (x - unit _ ν + unit _ μ)) (S.ef (x + unit _ μ)) ≤ a0 S := by
    exact (star_dists S x μ ν).2.1
  have hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
      hs (((plaq U₀ ν μ y : Matˣ) : Mat) - 1) ≤ hgt := by
    intro ν hν y hy
    rcases hmem ν y hy with rfl | rfl
    · refine hplaq y ν (fun c hc => ?_) (hSix ν hν).1
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl (hself _)
      · exact Or.inl (hnb _ ν)
      · exact Or.inr (hself _)
      · exact Or.inr (hnxν ν)
    · refine hplaq _ ν (fun c hc => ?_) (hSix ν hν).2
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inl (hnb' x ν)
      · exact Or.inl (star_dists S x μ ν).2.2.1
      · exact Or.inr (hnxνμ ν)
      · exact Or.inr (star_dists S x μ ν).2.2.2
  have hnear_y (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) (hy : y = x ∨ y = x - unit _ ν) :
      (dist (S.ef y) (S.ef x) ≤ a0 S ∨ dist (S.ef y) (S.ef (x + unit _ μ)) ≤ a0 S) ∧
      (dist (S.ef (y + unit _ ν)) (S.ef x) ≤ a0 S ∨ dist (S.ef (y + unit _ ν)) (S.ef (x + unit _ μ)) ≤ a0 S) ∧
      (dist (S.ef (y + unit _ μ)) (S.ef x) ≤ a0 S ∨ dist (S.ef (y + unit _ μ)) (S.ef (x + unit _ μ)) ≤ a0 S) := by
    rcases hy with rfl | rfl
    · exact ⟨Or.inl (hself _), Or.inl (hnb _ ν), Or.inr (hself _)⟩
    · exact ⟨Or.inl (hnb' _ ν), Or.inl (star_dists S x μ ν).2.2.1, Or.inr (hnxνμ ν)⟩
  have hAm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
      ‖A ν y‖ ≤ m₀ ∧ ‖A μ y‖ ≤ m₀ ∧ ‖A μ (y + unit _ ν)‖ ≤ m₀ ∧ ‖A ν (y + unit _ μ)‖ ≤ m₀ := by
    intro ν _ y hy
    obtain ⟨h0, h1, h2⟩ := hnear_y ν y (hmem ν y hy)
    exact ⟨hm₀ y h0 ν, hm₀ y h0 μ, hm₀ _ h1 μ, hm₀ _ h2 ν⟩
  have hTr : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))), ∀ Z : Mat,
      ‖Ad (U₀ ν y) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U₀ μ y) Z‖ ≤ 2 * ‖Z‖ := by
    intro ν _ y _ Z
    rw [GaugeGroup.opNorm_Ad (hU0 ν y), GaugeGroup.opNorm_Ad (hU0 μ y)]
    constructor <;> linarith [norm_nonneg Z]
  have hV : ∀ ν, ν ≠ μ → ∀ Z : Mat, ‖Ad (U₀.val ⟨x, ν, false⟩) Z‖ ≤ 2 * ‖Z‖ := by
    intro ν _ Z
    have hm : U₀.val ⟨x, ν, false⟩ ∈ G.carrier := by
      simp only [Config.val]
      exact G.carrier.inv_mem (hU0 _ _)
    rw [GaugeGroup.opNorm_Ad hm]
    linarith [norm_nonneg Z]
  have hDm : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
      ‖Dfw (aC TY) U₀ ν (A μ) y‖ ≤ m₁ ∧ ‖Dfw (aC TY) U₀ μ (A ν) y‖ ≤ m₁ := by
    intro ν _ y hy
    obtain ⟨h0, -, -⟩ := hnear_y ν y (hmem ν y hy)
    exact ⟨hm₁ y h0 μ ν, hm₁ y h0 ν μ⟩
  have hDν : ∀ ν, ν ≠ μ → ‖Dfw (aC TY) U₀ ν (A ν) (x - unit _ ν)‖ ≤ m₁ :=
    fun ν _ => hm₁ _ (Or.inl (hnb' x ν)) ν ν
  have hce : d.critical = expMul (aC TY) A U₀ := by
    funext ρ' z
    change AverageHolo.moveC U₀ (aC TY • A) ρ' z = expMul (aC TY) A U₀ ρ' z
    simp only [AverageHolo.moveC, expMul, Pi.smul_apply, mul_smul]
  -- the three terms
  have hcur0 := layerPair_U0_current G hG hGc hconn S n Q hn hS2 h27 hmc hM Y Ys U V d hOrbit μ x hx hSix
  have hDs : a ^ 3 * ‖Ds2 (aC TY) U₀ (D1 (aC TY) U₀ A) μ x‖ ≤ ρ := by
    have h := (hFB x μ μ).2.2
    have h3 : a ^ 3 ≤ vectorBlockSpacing TY x ^ 3 := pow_le_pow_left₀ hapos.le hax 3
    exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h
  rw [hce]
  exact moved_current_bound hG ha0 ha0a hL1 hρ0 hβ0 hhs hm0s U₀ hU0c A hlie μ x hP hAm hTr hV hDm hDν hcur0 hDs

end CoreLean.RetainedSmallField

end
