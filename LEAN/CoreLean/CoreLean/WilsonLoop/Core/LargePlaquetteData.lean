module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.BackgroundLayers
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.MinimalSequenceCollar
public import CoreLean.WilsonLoop.Core.StraightPlaquettes

/-!
# A large plaquette of a minimiser has a large plaquette of its data nearby

Let `U` be the minimal configuration for regular data `V`, and `p` a plaquette of the fine lattice in
the layer `n` which exceeds `τ` in the unit of the layer.  If the points near `p` lie in the layer
`n`, then a plaquette of `V_n` near `p` exceeds `τ/(2B₃)` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:large-plaquette-data`).

The proof compares `U` with the minimal configuration `U_Y` of the minimal sequence of a set `Y`
about `p`, for the averages of the straight extension of `V_n`.  These are the averages of `U` on the
layer `n` of that sequence, and near them on the lower layers, which lie near the complement of `Y`.
So the plaquettes of `U_Y` and `U` at `p` differ by little.  The plaquettes of the data of `U_Y` are
trivial or plaquettes of `V_n`.  If all of these were at most `τ/(2B₃)`, the plaquette of `U_Y` at
`p` would be at most `τ/2`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsLargePlaqDataConstants`: `lem:large-plaquette-data` at
  given numbers.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_isLargePlaqDataConstants`: the numbers exist.

## Implementation notes

* **One layer.**  The Core allows a set `Y` in `Ω_{i-1} ∖ Ω_{i+2}`, but its proof applies
  `lem:localised-background`, which asks for `Y ⊆ Ω_i`.  The statement here is for a set `Y` in one
  layer `Ω_n ∖ Ω_{n+1}`.  This is the case in which the Core uses the lemma: part (f) of the proof of
  `prop:operation-failures`, where the sequence has the layer `n` only near the plaquette.
* **The distance.**  With `Y` in one layer all lengths are in the unit `a_n`: the corners of `p` have
  the distance `(d + 22 M_c) a_n` from the complement of `Y`.

## References

* Core, `lem:large-plaquette-data`, `lem:localised-background`, `lem:two-minimisers`(ii),
  `thm:minimiser`, `cor:axial-straight`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.MinimiserConstants

open Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A large plaquette of a minimiser** (Core, `lem:large-plaquette-data`) at the numbers `c`, `Cα`,
`δ`: let `U` be the minimal configuration in the axial gauge for data `V` which are regular on a
support `W` with a constant `ε ≤ c`, `Y ⊆ W ∩ (Ω_n ∖ Ω_{n+1})` a union of cubes of the side
`M_c a_n`, and `p` a plaquette of the fine lattice with `(a_n/a_0)²|U(∂p) - 1| > τ` whose corners
have the distance `(d + 22 M_c) a_n` at least from the complement of `Y`.  If `Cα e^{-δd} ε ≤ τ/4`,
then a plaquette of `V_n` in `Y` exceeds `τ/(2B₃)`. -/
def IsLargePlaqDataConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (c Cα δ : ℝ) : Prop :=
  0 < c ∧ 0 < Cα ∧ 0 < δ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R), eMc ≤ e → 27 ≤ R →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {V : Data G S} {ε : ℝ}, 0 ≤ ε →
    ε ≤ c → IsRegularData hr D W.sites V ε → ∀ F : GField G S.size,
    F = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V).extend
      V.background →
    ∀ {n : ℕ} (hn : n ≤ S.k) {hc : eMc + n ≤ S.mT + S.k} {Y : Finset (Site S.size)},
    (S.grid (eMc + n) hc).IsUnion Y → Y ⊆ W.sites ∩ (D.Ω n \ D.Ω (n + 1)) →
    ∀ (μ ν : Fin 4) (x : Site S.size) {τ d : ℝ}, 0 ≤ d →
    (∀ w ∈ plaqCorners x μ ν, ∀ z ∉ Y, (d + 22 * (S.L : ℝ) ^ eMc) * (S.L : ℝ) ^ n ≤ dinf w z) →
    Cα * Real.exp (-δ * d) * ε ≤ τ / 4 →
    τ < (S.spacing n / S.spacing 0) ^ 2 * plaqDev F (x, μ, ν) →
    ∃ p ∈ plaquettesIn ((S.cells n hn).pointsIn Y), τ / (2 * K.B₃) < plaqDev (V n) p

omit [NeZero N] in
/-- The plaquettes of regular data in a set in the layer `n` are plaquettes of `V_n`. -/
private theorem plaqDev_le_of_isRegularData {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {hr : G.IsLogRadius r} {W Y : Finset (Site S.size)} {V : Data G S}
    {ε : ℝ} (hV : IsRegularData hr D W V ε) {n : ℕ} {hn : n ≤ S.k}
    (hY : Y ⊆ W ∩ (D.Ω n \ D.Ω (n + 1))) {p : Site (S.cellNum n) × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn ((S.cells n hn).pointsIn Y)) : (plaqDev (V n) p : ℝ) ≤ ε := by
  obtain ⟨hlt, hpY⟩ := mem_plaquettesIn.1 hp
  have hcY := Scales.plaqCorners_subset_pointsIn_iff.1 hpY
  have hΩ : ∀ z ∈ Y, z ∈ D.Ω n ∧ z ∉ D.Ω (n + 1) := fun z hz ↦
    mem_sdiff.1 (mem_inter.1 (hY hz)).2
  have h1 := hV n hn p (D.mem_layerPlaquettes.2 ⟨hlt,
    ⟨_, mem_insert_self _ _, (hΩ _ (hcY (mem_insert_self _ _))).1⟩, fun z hz ↦ (hΩ z (hcY hz)).2⟩)
    (hcY.trans (hY.trans inter_subset_left))
  refine (le_of_eq (congrArg _ (plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)))).trans h1
  obtain ⟨hb1, -⟩ := mem_bondsIn.1 hb
  have hb2 := (hΩ _ (CubeGrid.mem_pointsIn.1 (hpY hb1))).1
  cases n with
  | zero => rfl
  | succ n => exact (ite_eq_left (Or.inl hb2)).symm

/-- **The numbers of `lem:large-plaquette-data` exist** for the numbers `K` of `thm:minimiser` with
`M₁`, `R₂` large and a block size `M_c` large for `K`. -/
theorem exists_isLargePlaqDataConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
      ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
        ∃ c Cα δ : ℝ, K.IsLargePlaqDataConstants hr hG eMc c Cα δ := by
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, -, hR₂, ha₀, hβ₀, hδ, hC, Hcmp⟩ :=
    DomainSeq.exists_comparison_plaqDev_of_dinf (N := N) hG hr L 2
  obtain ⟨Cs, hCs, cs, hcs, Hst⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet_of_subset hr hG
  refine ⟨m₁, R₂ + 1, fun K hK hKe hKR' ↦ ⟨m₁ + Q + K.eM₁ + K.R₂ + 3, fun eMc heMc₀ ↦ ?_⟩⟩
  have hB0 : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hCs0 : 0 < Cs := one_pos.trans_le hCs
  refine ⟨min (min K.a₁v (a₀ / K.B₃)) (min (β₀ / (Cs * K.B₃)) (cs / K.B₃)), C * (Cs * K.B₃), δ / 2,
    lt_min (lt_min K.a₁v_pos (by positivity)) (lt_min (by positivity) (by positivity)),
    by positivity, by positivity, ?_⟩
  intro S hSL e he R _ D hle hR heM₁ W V ε hε hεc hV F hF n hn hc Y hY hYW μ ν x τ d hd hdist hsmall
    hlarge
  have hεa₁ : ε ≤ K.a₁v := hεc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hBε : K.B₃ * ε ≤ a₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB0).1 (hεc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hβ : Cs * (K.B₃ * ε) ≤ β₀ := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hCs0 hB0)).1
      (hεc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαcs : K.B₃ * ε ≤ cs := by
    rw [mul_comm]
    exact (le_div_iff₀ hB0).1 (hεc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hBε0 : 0 ≤ K.B₃ * ε := mul_nonneg hB0.le hε
  -- the sizes
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h ↦ Nat.pow_le_pow_right hLp h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc := by
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ :=
          Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have heMc : eMc ≤ S.mT := hle.trans he
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ :=
          Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hRe : 27 * S.L ^ eMc ≤ R * S.L ^ e := Nat.mul_le_mul hR (hple hle)
  have hLeMc : 6 * S.L ≤ 27 * S.L ^ eMc := by
    have h1 : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
    omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ :=
    (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  -- the set `Y`
  have hYn : (S.cells n hn).IsUnion Y := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hYΩ : ∀ z ∈ Y, z ∈ D.Ω n ∧ z ∉ D.Ω (n + 1) := fun z hz ↦
    mem_sdiff.1 (mem_inter.1 (hYW hz)).2
  have hYW' : Y ⊆ W.sites := hYW.trans inter_subset_left
  set M : ℝ := (S.L : ℝ) ^ eMc with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by exact_mod_cast hLp)
  have hLn : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hLp)
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ C * (Cs * K.B₃) * Real.exp (-(δ / 2) * d) * ε := by positivity
    linarith only [this, hsmall]
  by_contra! hcon
  -- the minimal sequence of `Y` and its data
  set D' := minimalSeq S eMc 1 Y heMc n hn with hD'
  have hJ : D'.Ω (n + 1) = ∅ := minimalSeq_Ω_succ
  have hΩ : ∀ i, D'.Ω i ⊆ D.Ω i := fun i ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [D.Ω_zero]; exact subset_univ _
    rcases Nat.lt_or_ge n i with hni | hni
    · rw [hD', minimalSeq_Ω, minimalΩ_of_lt hni]; exact empty_subset _
    · rw [hD', minimalSeq_Ω_of_le hni]
      exact (minimalDomain_subset hi).trans fun z hz ↦ D.Ω_anti hni (hYΩ z hz).1
  let W' : D'.Support K.eM₁ heM₁ K.R₂ :=
    { sites := Y
      isUnion := hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))
      mem_of_dinf_le := fun z y hy h ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | h1
        · rw [show D'.Ω 1 = ∅ from hJ] at hy
          exact absurd hy (notMem_empty _)
        · exact (minimalSeqSupport (heM₁ := heM₁) (R₂ := K.R₂) (M₁ := 1) (heMc := heMc) (hn := hn)
            (hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (hg := by omega)
            (fun _ ↦ hY.of_dvd (Scales.grid_side_dvd _ _ (by omega))) one_pos
            hMc).mem_of_dinf_le z y hy h }
  set V' : Data G S := Data.averages hr (straightExt S n hn (V n)) with hV'def
  set ε' : ℝ := min (τ / (2 * K.B₃)) ε with hε'
  have hε'0 : 0 ≤ ε' := le_min (by positivity) hε
  have hV' : IsRegularData hr D' Y V' ε' :=
    Scales.PlaqSmallOn.isRegularData_averages_straightExt hr D' (fun p hp ↦ le_min (hcon p hp)
      (plaqDev_le_of_isRegularData hV hYW hp)) hε'0 hYn hJ
  -- the two minimisers
  obtain ⟨hcU, hrU, haxU⟩ := hK.axialMinimiser_spec hSL D W (by omega)
    ((Nat.mul_le_mul_left _ hMc).trans hRe) (hLeMc.trans hRe) hTen hε hεa₁ hV
  obtain ⟨hcU', hrU', haxU'⟩ := hK.axialMinimiser_spec hSL D' W' (by omega)
    (Nat.mul_le_mul_left _ hMc) hLeMc hTen hε'0 ((min_le_right _ _).trans hεa₁) hV'
  have hm₁k : m₁ ≤ S.mT + S.k := hKe.trans heM₁
  let Wm : D'.Support m₁ hm₁k (R₂ + 1) :=
    { sites := Y
      isUnion := W'.isUnion.of_dvd (Scales.grid_side_dvd _ _ hKe)
      mem_of_dinf_le := fun x y hy h ↦ W'.mem_of_dinf_le x y hy
        (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hKR' (hple hKe)))) }
  -- the averages of `U` are near the data
  have hdiff : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ Y →
      (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Y →
      ‖((fieldAverage S hr i hi ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v
        K.a₁v V).extend V.background) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤
          Cs * (K.B₃ * ε) := fun i hi b hb h1 h2 ↦ by
    have hin := DomainSeq.le_of_mem_layerBonds hJ hb
    rw [hV'def, Data.averages_apply_of_le hr _ hi]
    exact (bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg hCs0.le hBε0)).1
      (Hst .mean D hBε0 hαcs _ ⟨hrU, hcU.1.2⟩ haxU hn hYn hYW (fun _ _ ↦ rfl) hin b h1 h2)
  -- a point outside `Ω_n(Y)` is near the complement of `Y`
  have hdeep : ∀ z ∉ D'.Ω n, ∃ y ∉ Y, (dinf z y : ℝ) ≤ 20 * M * (S.L : ℝ) ^ n := fun z hz ↦ by
    rw [hD', minimalSeq_Ω_of_le le_rfl] at hz
    obtain ⟨y, hy, hyz⟩ := exists_dinf_le_of_notMem_minimalDomain hc hz
    refine ⟨y, mem_compl.1 hy, ?_⟩
    rw [dinf_comm, hM]
    exact_mod_cast hyz.trans (minimalDepth_le_twenty_mul (Nat.one_le_pow _ _ hLp) n)
  have hLn0 : (0 : ℝ) < (S.L : ℝ) ^ n := one_pos.trans_le hLn
  have hdL : 0 ≤ d * (S.L : ℝ) ^ n := mul_nonneg hd hLn0.le
  have hML : (S.L : ℝ) ^ n ≤ M * (S.L : ℝ) ^ n := le_mul_of_one_le_left hLn0.le hM1
  have hcor : plaqCorners x μ ν ⊆ Y ∩ D'.Ω n := fun w hw ↦ by
    refine mem_inter.2 ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
    · have h1 := hdist w hw w h
      rw [dinf_self, Nat.cast_zero] at h1
      linarith only [h1, hdL, hML, hLn0]
    · obtain ⟨y, hy, hwy⟩ := hdeep w h
      have h1 := hdist w hw y hy
      linarith only [h1, hwy, hdL, hML, hLn0]
  -- the comparison at `p`
  have hcmp := Hcmp hSL ((Nat.mul_le_mul_left 10 (hple hKe)).trans_lt hTen) D D' (by omega)
    (by omega) (((Nat.lt_pow_self (by omega : 1 < S.L)).le.trans
      (hple (by omega : R₂ ≤ eMc - m₁))).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (le_trans (by omega) (hLeMc.trans hRe)) hΩ (W.supportCollar hR2) Wm hYW' hcU
    (regularFields_mono hBε hrU) haxU hcU'
    (regularFields_mono ((mul_le_mul_of_nonneg_left (min_le_right _ _) hB0.le).trans hBε) hrU')
    haxU' (mul_nonneg hCs0.le hBε0) hβ hdiff hJ μ ν x n hn hcor d hd
    fun _ w hw i hi b hb h1 h2 hne ↦ by
      have hin := DomainSeq.le_of_mem_layerBonds hJ hb
      rcases hin.eq_or_lt with rfl | hin
      · refine absurd ?_ hne
        rw [hV'def, Data.averages_apply_of_le hr _ hi, fieldAverage_straightExt_self]
        exact hcU.1.2 i hi b (D.mem_layerBonds.2 ⟨Or.inl (hYΩ _ h1).1, (hYΩ _ h1).2, (hYΩ _ h2).2⟩)
          (hYW' h1) (hYW' h2)
      · obtain ⟨y, hy, hby⟩ := hdeep _ fun h ↦ (D'.mem_layerBonds.1 hb).2.1 (D'.Ω_anti hin h)
        have h3 := hdist w hw y hy
        have h4 : (dinf w y : ℝ) ≤ dinf w ((S.cells i hi).centre b.2) +
            dinf ((S.cells i hi).centre b.2) y := by exact_mod_cast dinf_triangle _ _ _
        linarith only [h3, h4, hby, hML]
  -- the plaquette of `U_Y` at `p`
  have hU'p := plaqDev_extend_le_of_mem_regularFields D' hG (mul_nonneg hB0.le hε'0) hrU'
    V'.background hn hcor
  have ha0 : 0 < S.spacing 0 := S.spacing_pos 0
  have han : 0 < S.spacing n := S.spacing_pos n
  have hratio : (S.spacing n / S.spacing 0) ^ 2 * (S.spacing 0 / S.spacing n) ^ 2 = 1 := by
    rw [← mul_pow, div_mul_div_cancel₀ ha0.ne', div_self han.ne', one_pow]
  have hBε' : K.B₃ * ε' ≤ τ / 2 := by
    calc K.B₃ * ε' ≤ K.B₃ * (τ / (2 * K.B₃)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hB0.le
      _ = τ / 2 := by field_simp
  have hq : 0 ≤ (S.spacing 0 / S.spacing n) ^ 2 := sq_nonneg _
  have h1 : (plaqDev F (x, μ, ν) : ℝ) ≤ (τ / 2 + τ / 4) * (S.spacing 0 / S.spacing n) ^ 2 := by
    rw [hF]
    have h2 := (abs_le.1 hcmp).1
    have h3 := mul_le_mul_of_nonneg_right hBε' hq
    have h4 : C * (Real.exp (-(δ / 2) * d) * (Cs * (K.B₃ * ε))) ≤ τ / 4 :=
      (le_of_eq (by ring)).trans hsmall
    have h5 := mul_le_mul_of_nonneg_right h4 hq
    rw [coe_plaqDev] at hU'p ⊢
    linarith only [h2, h3, h5, hU'p]
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (S.spacing n / S.spacing 0))
  have h3 : (S.spacing n / S.spacing 0) ^ 2 * ((τ / 2 + τ / 4) *
      (S.spacing 0 / S.spacing n) ^ 2) = τ / 2 + τ / 4 := by
    rw [mul_left_comm, hratio, mul_one]
  linarith only [h2, h3, hlarge, hτ0]

end CoreLean.WilsonLoop.MinimiserConstants

end

end
