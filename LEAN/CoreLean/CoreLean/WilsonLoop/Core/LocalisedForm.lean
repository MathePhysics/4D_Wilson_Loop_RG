module

public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.WilsonLoop.Core.ComparisonField
public import CoreLean.WilsonLoop.Core.LocalisedSequence
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.TransportedData

/-!
# The new background on a smaller support

Core (`BALABAN_CORE.tex`), `lem:localised-background`: `U` is the minimal configuration of a new sequence `D` of the order `n + 1` on a support `W`, `D'` a sequence whose domains lie in those of `D`, on a
support `Y ⊆ W ∩ Ω_n`, and `U_Y` the minimal configuration of `D'` on `Y` for the averages of the straight extensions of `V_{n+1}` and `V_n` with the transport factor of the bonds which leave `Ω_{n+1}`
(`transportedData`). Both are in the axial gauge. Then `U_Y = (e^{ia₀ℋ}U)^w` on the bonds of `Y`, and `ℋ`, its covariant differences, `D^*_U D_U ℋ`, `w - 1`, and the difference of the averages of the order `n`
decay in the weighted distance from the bonds of the layers of `D'` near the complement of `Y`.

* `DomainSeq.IsNearEdge`, `DomainSeq.IsFarFromEdge`: the bonds of the set `S` of the Core, and the condition `d'(y, S) ≥ d`.
* `DomainSeq.HasLocalisedForm`: the conclusions (i), (ii), (iii), with the number `C e^{-δd} p` in the place of `ρ(d)`.
* `MinimiserConstants.exists_localisedForm_of_plaqDev`: **(v)**, with a bound `p` of the plaquettes of `U` near the bonds at which the data of the two configurations can differ.
* `MinimiserConstants.exists_localisedForm`: **(i)–(iv)**, the case `p = B₃ε`.
* `DomainSeq.isNearEdge_of_localisedSeq`: the first property for the sequence of a label localised to a set.

The second property of the Core, that no point of `Y` near its complement lies near the boundary of `Ω_{n+1}`, is not assumed: the statements hold in the form (iv), and its factor `L²` is part of the constant `C`,
which depends on `L`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Lattices Blocks DomainSeq SeqDom SequenceIndex MultiscaleAverages RetainedGauge RetainedVariational WalkLocal

namespace DomainSeq

/-- A site is within the distance `20 M_c a_{n+1}` of the complement of `Y`. -/
def IsNearEdge {S : Scales} (eMc n : ℕ) (Y : Finset (Site S.size)) (x : Site S.size) : Prop :=
  ∃ z ∉ Y, dinf x z ≤ 20 * S.L ^ eMc * S.L ^ (n + 1)

/-- **The weighted distance of the block of `x` from the set `S`** of the bonds of the layers with an end near the complement of `Y` is at least `d`. -/
def IsFarFromEdge {S : Scales} {eMc : ℕ} {he : eMc ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S eMc he R) (n : ℕ) (Y : Finset (Site S.size)) (x : Site S.size) (d : ℝ) : Prop :=
  ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, IsNearEdge eMc n Y ((S.cells i hi).centre b.2) ∨ IsNearEdge eMc n Y ((S.cells i hi).centre (b.2 + unit _ b.1)) →
    d ≤ D.toSeqDom.dF (SmallFieldBlocks.bc D.toSeqDom.toDomSeq (x.cast D.size_eq_N0)) (((S.cells i hi).centre b.2).cast D.size_eq_N0)

/-- **The conclusions (i)–(iii) of `lem:localised-background`** for the fields `U` and `X` on `Y`, with `C e^{-δd} p` in the place of `ρ(d)`: `X = (e^{ia₀A}U)^w` on the bonds of `Y`, with `A` in `𝔤` and `w` in `G`; the
bounds of `A` in the units of the layer and of `w - 1`; and the averages of the order `n`. -/
def HasLocalisedForm {S : Scales} {eMc : ℕ} {he : eMc ≤ S.mT} {R : ℕ} [NeZero N] [NeZero R] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (D : DomainSeq S eMc he R) {n : ℕ} (hn : n ≤ S.k)
    (Y : Finset (Site S.size)) (U X : GField G S.size) (C δ p : ℝ) : Prop :=
  let U₁ : Config N (SequenceAverages.N0 D.toSeqDom) := U.toConfig.cast D.size_eq_N0
  ∃ (A : Form1 N (SequenceAverages.N0 D.toSeqDom)) (w : Site (SequenceAverages.N0 D.toSeqDom) → GLN), (∀ μ x, A μ x ∈ G.lie) ∧ (∀ x, w x ∈ G.carrier) ∧
    (∀ μ (x : Site S.size), x ∈ Y → x + unit _ μ ∈ Y →
      X.toConfig.cast D.size_eq_N0 μ (x.cast D.size_eq_N0) = (AverageHolo.moveC U₁ (PairConcrete.aC D.toSeqDom • A)).gauge w μ (x.cast D.size_eq_N0)) ∧
    (∀ (x : Site S.size) (d : ℝ), 0 ≤ d → D.IsFarFromEdge n Y x d →
      (∀ μ, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ (x.cast D.size_eq_N0)‖ ≤ C * (Real.exp (-(δ * d)) * p)) ∧
      (∀ i, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) ^ 2 * ‖retainedBackgroundGradient U₁ A i (x.cast D.size_eq_N0)‖ ≤ C * (Real.exp (-(δ * d)) * p)) ∧
      (∀ μ, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) ^ 3 *
        ‖Ds2 (PairConcrete.aC D.toSeqDom) U₁ (D1 (PairConcrete.aC D.toSeqDom) U₁ A) μ (x.cast D.size_eq_N0)‖ ≤ C * (Real.exp (-(δ * d)) * p)) ∧
      ‖((w (x.cast D.size_eq_N0) : GLN) : Mat) - 1‖ ≤ C * (Real.exp (-(δ * d)) * p)) ∧
    ∀ b : Fin 4 × Site (S.cellNum n), S.bondCells hn b ⊆ Y → (∀ x ∈ S.bondCells hn b, n ≤ D.toDomSeq.sc x) →
      ∀ d : ℝ, 0 ≤ d → (∀ x ∈ S.bondCells hn b, D.IsFarFromEdge n Y x d) →
      ‖(((fieldAverage S hr n hn X b.1 b.2 * (fieldAverage S hr n hn U b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ C * (Real.exp (-(δ * d)) * p)

/-- **The first property of `lem:localised-background` for a sequence localised to a set `Y`** (Core, its proof, "The localised sequence"): a bond of a layer of the localised sequence which is not a bond of the
layer of the same index of the sequence has an end near the complement of `Y`. -/
theorem isNearEdge_of_localisedSeq {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {eMc M₁ : ℕ} {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e}
    {hR : 27 ≤ R} {n : ℕ} (hn : n + 1 ≤ S.k) (hM₁ : M₁ ≤ S.L ^ eMc) (hΩ : D.Ω (n + 2) = ∅) {i : ℕ} (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR (n + 1) hn).layerBonds i hi) (hb' : b ∉ D.layerBonds i hi) :
    IsNearEdge eMc n Y ((S.cells i hi).centre b.2) ∨ IsNearEdge eMc n Y ((S.cells i hi).centre (b.2 + unit _ b.1)) := by
  by_contra hne
  rw [not_or] at hne
  -- a site which is not near the complement lies in every domain of the minimal sequence
  have key : ∀ x, ¬ IsNearEdge eMc n Y x → ∀ j, x ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR (n + 1) hn).Ω j ↔ x ∈ D.Ω j := fun x hx j => by
    rw [localisedSeq_Ω, Finset.mem_inter, and_iff_left_iff_imp]
    intro hxj
    have hj : j ≤ n + 1 := by
      by_contra h
      have h1 := D.Ω_anti (by omega : n + 2 ≤ j) hxj
      rw [hΩ] at h1
      exact Finset.notMem_empty _ h1
    refine (minimalSeq S eMc M₁ Y heMc (n + 1) hn).Ω_anti hj
      (subset_minimalSeq_Ω_of_distGE_two_mul hM₁ le_rfl (A := {x}) (distGE_singleton_right_iff.2 fun z hz => ?_) (Finset.mem_singleton_self x))
    have h1 : 20 * S.L ^ eMc * S.L ^ (n + 1) < dinf x z := by
      by_contra h
      exact hx ⟨z, Finset.mem_compl.1 hz, not_lt.1 h⟩
    have h2 : 2 * (27 + S.L) * S.L ^ eMc * S.L ^ (n + 1 - 1) ≤ 20 * S.L ^ eMc * S.L ^ (n + 1) := by
      have h3 := S.three_le_L
      calc 2 * (27 + S.L) * S.L ^ eMc * S.L ^ (n + 1 - 1) ≤ 20 * S.L * S.L ^ eMc * S.L ^ (n + 1 - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by rw [Nat.add_sub_cancel]; ring
    rw [dinf_comm]
    omega
  rw [mem_layerBonds, key _ hne.1, key _ hne.2, key _ hne.1, key _ hne.2] at hb
  exact hb' (D.mem_layerBonds.2 hb)

end DomainSeq

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`lem:localised-background`(v)** (see the module documentation): `U` is the minimal configuration of the new sequence `D` for data `V` which are regular on `W` with the constant `ε`, `D'` has the first property,
and `p ≤ B₃ε` bounds the plaquettes of `U` in the domains `Ω_n` and `Ω_{n+1}` within the distance `2 a_{n+1}` of the bonds of the layers of `D'` in `Y` which are not bonds of the layers of `D`. -/
theorem exists_localisedForm_of_plaqDev [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), eMc ≤ e → 27 * S.L ^ eMc ≤ R * S.L ^ e →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {he' : eMc ≤ S.mT} (D' : DomainSeq S eMc he' 27) (W' : D'.Support K.eM₁ heM₁ K.R₂), (∀ i, D'.Ω i ⊆ D.Ω i) → W'.sites ⊆ W.sites → W'.sites ⊆ D.Ω n →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, b ∉ D.layerBonds i hi →
        IsNearEdge eMc n W'.sites ((S.cells i hi).centre b.2) ∨ IsNearEdge eMc n W'.sites ((S.cells i hi).centre (b.2 + unit _ b.1))) →
    ∀ {V : Data G S} {ε p : ℝ}, 0 ≤ ε → ε ≤ c → 0 ≤ p → p ≤ K.B₃ * ε → IsRegularData hr D W.sites V ε →
    let 𝔱 := TransportRule.mean S hr hG
    let U := axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V
    let F := U.extend V.background
    let V' := transportedData S hr 𝔱 (D.Ω (n + 1)) n hn (fieldAverage S hr (n + 1) hn F) (fieldAverage S hr n (Nat.le_of_succ_le hn) F)
    (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, b ∉ D.layerBonds i hi → (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
      ∀ j, n ≤ j → j ≤ n + 1 → ∀ y μ ρ, plaqCorners y μ ρ ⊆ D.Ω j → (∀ z ∈ plaqCorners y μ ρ, dinf z ((S.cells i hi).centre b.2) ≤ 2 * S.L ^ (n + 1)) →
        (plaqDev F (y, μ, ρ) : ℝ) ≤ p * (S.spacing 0 / S.spacing j) ^ 2) →
    IsRegularData hr D' W'.sites V' K.a₁v ∧
      D'.HasLocalisedForm hr (Nat.le_of_succ_le hn) W'.sites (U.extend 1) ((axialMinimiser hr D' W'.sites hG 𝔱 K.a₀v K.a₁v V').extend 1) C δ p := by
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨0, 0, fun K _ _ _ => ⟨0, fun _ _ => ⟨1, 1, 1, one_pos, one_pos, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩⟩⟩
  obtain ⟨hL3, -⟩ := hL
  obtain ⟨m₁, R₂, Q, a₀, β₀, δ, C, hm₁, -, hR₂, ha₀, hβ₀, hδ, hC, Hcmp⟩ := exists_comparison_field hG hr L 2
  obtain ⟨cs, hcs, Hmix⟩ := exists_norm_fieldAverage_sub_transportedData_le_near (N := N) hG hr L
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := exists_isRegularData_of_fieldAverage_close hG hr L
  refine ⟨m₁, R₂ + 1, fun K hK hKe hKR' => ⟨m₁ + Q + K.eM₁ + K.R₂ + R₂ + 3, fun eMc heMc₀ => ?_⟩⟩
  have hB1 := K.one_le_B₃
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  set A : ℝ := max 1 (4 * (59 * Real.sqrt N)) * (L : ℝ) ^ 2 with hA
  have hLA : (L : ℝ) ^ 2 ≤ A := le_mul_of_one_le_left (zero_le_one.trans hL2) (le_max_left _ _)
  have hA1 : 1 ≤ A := hL2.trans hLA
  set T : ℝ := 2 * ((L : ℝ) ^ 2 * K.B₃) + 2 * (A * K.B₃) with hT
  have hLB : 1 ≤ (L : ℝ) ^ 2 * K.B₃ := one_le_mul_of_one_le_of_one_le hL2 hB1
  have hAB : 1 ≤ A * K.B₃ := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hT1 : 1 ≤ T := by linarith only [hT, hLB, hAB]
  have hTC : 1 ≤ C₂ * T := one_le_mul_of_one_le_of_one_le hC₂ hT1
  have ha₁ := K.a₁v_pos
  set κ : ℝ := min (min a₀ cs) (min (min β₀ r₂) K.a₁v) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min ha₀ hcs) (lt_min (lt_min hβ₀ hr₂) ha₁)
  have hX : 1 ≤ K.B₃ * (C₂ * T) := one_le_mul_of_one_le_of_one_le hB1 hTC
  have hX0 : 0 < K.B₃ * (C₂ * T) := one_pos.trans_le hX
  refine ⟨κ / (K.B₃ * (C₂ * T)), C * A, δ / 2, div_pos hκ0 hX0, mul_pos hC (one_pos.trans_le hA1), half_pos hδ, ?_⟩
  intro S hSL e he R _ D hle hRe heM₁ W n hn hΩ he' D' W' hsub hYW hYΩ hfirst V ε p hε hεc hp hpε hV 𝔱 U F V' hplaq
  subst hSL
  have hr' := hr
  have hG' := hG
  -- the sizes of the blocks
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have hKeM : K.eM₁ ≤ eMc := by omega
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc :=
    calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
  -- the numbers
  have hεX : K.B₃ * (C₂ * T) * ε ≤ κ := by rw [mul_comm]; exact (le_div_iff₀ hX0).1 hεc
  have hB0 : 0 < K.B₃ := one_pos.trans_le hB1
  have hTε : 0 ≤ T * ε := mul_nonneg (one_pos.trans_le hT1).le hε
  have hCTε : 0 ≤ C₂ * (T * ε) := mul_nonneg (one_pos.trans_le hC₂).le hTε
  have hε3 : K.B₃ * (C₂ * (T * ε)) ≤ κ := le_trans (le_of_eq (by ring)) hεX
  have hε2 : C₂ * (T * ε) ≤ κ := (le_mul_of_one_le_left hCTε hB1).trans hε3
  have hε1 : T * ε ≤ κ := (le_mul_of_one_le_left hTε hC₂).trans hε2
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg hB0.le hε
  have hABε : 0 ≤ A * (K.B₃ * ε) := mul_nonneg (one_pos.trans_le hA1).le hBε
  have hTe : T * ε = 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) + 2 * (A * (K.B₃ * ε)) := by rw [hT]; ring
  have hLBε : K.B₃ * ε ≤ (S.L : ℝ) ^ 2 * (K.B₃ * ε) := le_mul_of_one_le_left hBε hL2
  have hBεκ : K.B₃ * ε ≤ κ := by linarith only [hTe, hLBε, hε1, hABε, hBε]
  have hAp0 : 0 ≤ A * p := mul_nonneg (one_pos.trans_le hA1).le hp
  have hApε : A * p ≤ A * (K.B₃ * ε) := mul_le_mul_of_nonneg_left hpε (one_pos.trans_le hA1).le
  have hβε : A * p ≤ κ := by linarith only [hTe, hLBε, hε1, hABε, hBε, hApε]
  have hLp' : (S.L : ℝ) ^ 2 * p ≤ κ := (mul_le_mul_of_nonneg_right hLA hp).trans hβε
  have hκa₀ : κ ≤ a₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hκcs : κ ≤ cs := (min_le_left _ _).trans (min_le_right _ _)
  have hκβ : κ ≤ β₀ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκr : κ ≤ r₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκa₁ : κ ≤ K.a₁v := (min_le_right _ _).trans (min_le_right _ _)
  have hεa₁ : ε ≤ K.a₁v := (le_mul_of_one_le_left hε hB1).trans (hBεκ.trans hκa₁)
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos hB0 ha₁
    linarith only [h1, h2]
  -- the minimiser on the support `W`
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  have hRM : 4 * S.L ≤ R * S.L ^ e := le_trans (by omega) hRe
  have hRM2 : 2 * S.L ≤ R * S.L ^ e := le_trans (by omega) hRe
  have hMin : ∀ {e₁ : ℕ} {he₁ : e₁ ≤ S.mT} {R₁ : ℕ} [NeZero R₁] (D₁ : DomainSeq S e₁ he₁ R₁) (W₁ : D₁.Support K.eM₁ heM₁ K.R₂) (_ : K.eM₁ ≤ e₁)
      (_ : 27 * S.L ^ eMc ≤ R₁ * S.L ^ e₁) {V₁ : Data G S} {ε₁ : ℝ} (_ : 0 ≤ ε₁) (_ : ε₁ ≤ K.a₁v) (_ : IsRegularData hr' D₁ W₁.sites V₁ ε₁),
      IsCritical hr' D₁ W₁.sites hG' K.a₀v V₁ (axialMinimiser hr' D₁ W₁.sites hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V₁) ∧
      axialMinimiser hr' D₁ W₁.sites hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V₁ ∈ regularFields D₁ W₁.sites hG' (K.B₃ * ε₁) ∧
      D₁.IsAxialGaugeOn W₁.sites (TransportRule.mean S hr' hG') hr' V₁
        (axialMinimiser hr' D₁ W₁.sites hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V₁) ∧
      MinimalOrbit hr' D₁ W₁.sites hG' K.a₀v K.a₁v K.B₃ := by
    intro e₁ he₁ R₁ _ D₁ W₁ h1 h2 V₁ ε₁ hε₁ hε₁' hV₁
    have hO : MinimalOrbit hr' D₁ W₁.sites hG' K.a₀v K.a₁v K.B₃ :=
      hK D₁ ⟨rfl, h1, (hMc.trans (Nat.le_mul_of_pos_left _ (by omega))).trans h2, hTen⟩ heM₁ W₁
    have hRM₁ : 2 * S.L ≤ R₁ * S.L ^ e₁ := le_trans (by omega) h2
    have hWL := W₁.containsLayerBlocks hRM₁ hR2
    have hWO := W₁.containsΩOneBonds (by omega : 0 < K.R₂)
    obtain ⟨hmin, hax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr' hG') hRM₁ hWL hWO hO ha₁.le (hV₁.mono hε₁')
    have hreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr' hG') hRM₁ hWL hWO hO hε₁ hε₁' hV₁
    exact ⟨hmin.isCritical (le_trans (by omega) h2) (W₁.supportCollar hR2) K.a₀v_pos K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
      (regularFields_mono (mul_le_mul_of_nonneg_left hε₁' hB0.le) hreg), hreg, hax, hO⟩
  obtain ⟨hcU, hrU, haxU, -⟩ := hMin D W (hKeM.trans hle) hRe hε hεa₁ hV
  have haxF : D.IsAxialGauge (TransportRule.mean S hr' hG') hr' F := haxU
  have hRM' : 2 * S.L ≤ 27 * S.L ^ eMc := by omega
  have hm₁k : m₁ ≤ S.mT + S.k := by omega
  let Wm : D'.Support m₁ hm₁k (R₂ + 1) := W'.mono hKe hKR'
  -- the data on the layers of the two sequences
  have hD'2 : ∀ i, n + 2 ≤ i → D'.Ω i = ∅ := fun i hi => Finset.subset_empty.1 ((hsub i).trans ((D.Ω_anti hi).trans_eq hΩ))
  have hcase : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, i ≤ n ∨ i = n + 1 := fun i hi b hb => by
    by_contra h
    have h2 := (D'.mem_layerBonds.1 hb).1
    rw [hD'2 i (by omega)] at h2
    exact h2.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
  have hsame : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, b ∈ D.layerBonds i hi → (S.cells i hi).centre b.2 ∈ W'.sites → fieldAverage S hr' i hi F b.1 b.2 = V' i b.1 b.2 := by
    intro i hi b hb hbD h1
    rcases hcase i hi b hb with h | rfl
    · obtain ⟨-, h3, h4⟩ := D.mem_layerBonds.1 hbD
      obtain rfl : i = n := le_antisymm h (by
        by_contra hlt
        exact h3 (D.Ω_anti (by omega : i + 1 ≤ n) (hYΩ h1)))
      have h5 : (b.1, b.2) ∉ S.bondsMeeting i hi (D.Ω (i + 1)) := fun h => (Scales.mem_bondsMeeting.1 h).elim h3 h4
      change _ = transportedData S hr' _ (D.Ω (i + 1)) i hn _ _ i b.1 b.2
      rw [transportedData_of_notMem hi h5, mixedData_of_notMem hi h5, fieldAverage_straightExt_self]
    · exact (transportedData_succ (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hbD).1)).symm
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W'.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W'.sites →
      ‖((fieldAverage S hr' i hi F b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ A * p := by
    intro i hi b hb h1 h2
    by_cases hbD : b ∈ D.layerBonds i hi
    · rw [hsame i hi b hb hbD h1, sub_self, norm_zero]
      exact hAp0
    rcases hcase i hi b hb with h | rfl
    · refine le_of_le_of_eq (Hmix rfl D (by omega) n hn hΩ (Z := Finset.univ) (fun _ => CubeGrid.isUnion_univ) (fun x _ => haxF x) hp (hLp'.trans hκcs) h b.1 b.2
        (Finset.mem_inter.2 ⟨hYΩ h1, Finset.mem_univ _⟩) (Finset.mem_inter.2 ⟨hYΩ h2, Finset.mem_univ _⟩)
        fun j hj hj' y μ ρ hc hz => hplaq i hi b hb hbD h1 h2 j hj hj' y μ ρ (hc.trans Finset.inter_subset_left) hz) ?_
      rw [hA]; ring
    · rw [← transportedData_succ (𝔱 := TransportRule.mean S hr' hG') (hr := hr') (Ω := D.Ω (n + 1)) (hn := hn) (V' := fieldAverage S hr' (n + 1) hn F)
        (Vn := fieldAverage S hr' n hnk F) (Scales.mem_bondsMeeting.2 ((D'.mem_layerBonds.1 hb).1.imp (fun h => hsub _ h) fun h => hsub _ h)), sub_self, norm_zero]
      exact hAp0
  have hVreg : IsRegularData hr' D' W'.sites V' (C₂ * (T * ε)) :=
    Hreg rfl (D := D) (D' := D') hRM' hsub W' (by omega) (by omega) hYW hBε hrU.1 V.background V' hAp0 hdev
      (by linarith only [hTe, hABε]) (by have h0 : 0 ≤ (S.L : ℝ) ^ 2 * (K.B₃ * ε) := hBε.trans hLBε
                                         linarith only [hTe, h0, hApε]) (hε1.trans hκr)
  obtain ⟨hcU', hrU', haxU', -⟩ := hMin D' W' hKeM le_rfl hCTε (hε2.trans hκa₁) hVreg
  refine ⟨hVreg.mono (hε2.trans hκa₁), ?_⟩
  -- the comparison
  obtain ⟨H, w, hH, hw, hXw, hbd, hav⟩ := Hcmp rfl ((Nat.mul_le_mul_left 10 (hple hKe)).trans_lt hTen) D D' (by omega) (by omega)
    (((Nat.lt_pow_self (by omega : 1 < S.L)).le.trans (hple (by omega : R₂ ≤ eMc - m₁))).trans (Nat.le_mul_of_pos_left _ (by omega))) hRM2 hsub
    (W.supportCollar hR2) Wm hYW hcU (regularFields_mono (hBεκ.trans hκa₀) hrU) haxU hcU' (regularFields_mono (hε3.trans hκa₀) hrU') haxU'
    hAp0 (hβε.trans hκβ) hdev
  have hfar : ∀ x d, D'.IsFarFromEdge n W'.sites x d → ∀ i (hi : i ≤ S.k), ∀ b' ∈ D'.layerBonds i hi, (S.cells i hi).centre b'.2 ∈ W'.sites →
      (S.cells i hi).centre (b'.2 + unit _ b'.1) ∈ W'.sites → fieldAverage S hr' i hi F b'.1 b'.2 ≠ V' i b'.1 b'.2 →
      d ≤ D'.toSeqDom.dF (SmallFieldBlocks.bc D'.toSeqDom.toDomSeq (x.cast D'.size_eq_N0)) (((S.cells i hi).centre b'.2).cast D'.size_eq_N0) :=
    fun x d hx i hi b' hb' h1 _ hne => hx i hi b' hb' (hfirst i hi b' hb' fun h => hne (hsame i hi b' hb' h h1))
  have hE : ∀ d : ℝ, C * (Real.exp (-(δ / 2) * d) * (A * p)) = C * A * (Real.exp (-(δ / 2 * d)) * p) := fun d => by rw [neg_mul]; ring
  refine ⟨H, w, hH, hw, hXw, fun x d hd hx => ?_, fun b hbY hsc d hd hx => ?_⟩
  · have h := hbd x d hd (hfar x d hx)
    rw [hE] at h
    exact h
  · -- the blocks of the ends lie in `Y`
    have hblk : ∀ x ∈ S.bondCells hnk b, (S.cells _ (D'.toDomSeq.sc_le x)).sites ((S.cells _ (D'.toDomSeq.sc_le x)).cubeOf x) ⊆ W'.sites := fun x hx z hz => by
      have h1 : (S.cells _ (D'.toDomSeq.sc_le x)).cubeOf z = (S.cells _ (D'.toDomSeq.sc_le x)).cubeOf x := CubeGrid.mem_sites.1 hz
      rcases Nat.eq_zero_or_pos (D'.toDomSeq.sc x) with h0 | h0
      · have hU : (S.cells _ (D'.toDomSeq.sc_le x)).IsUnion W'.sites := W'.isUnion.of_dvd (by
          show S.L ^ D'.toDomSeq.sc x ∣ _
          rw [h0, pow_zero]; exact one_dvd _)
        rw [hU.mem_iff_centre, h1, ← hU.mem_iff_centre]
        exact hbY hx
      · have hU := D'.isUnion_cells (D'.toDomSeq.sc_le x)
        refine W'.Ω_one_subset (D'.Ω_anti h0 ?_)
        rw [hU.mem_iff_centre, h1, ← hU.mem_iff_centre]
        exact (Finset.mem_sdiff.1 (D'.mem_sdiff_sc x)).1
    have h := hav hnk b hsc hblk d hd fun x hxb => hfar x d (hx x hxb)
    rw [hE] at h
    have e1 := fieldAverage_extend_congr hr (axialMinimiser hr D' W'.sites hG 𝔱 K.a₀v K.a₁v V') V'.background 1 hnk b hbY
    have e2 := fieldAverage_extend_congr hr U V.background 1 hnk b (hbY.trans hYW)
    exact (congrArg₂ (fun q₁ q₂ : G.carrier => ‖(((q₁ * q₂⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ C * A * (Real.exp (-(δ / 2 * d)) * p)) e1 e2).mp h

/-- **`lem:localised-background`(i)–(iv)** (see the module documentation): the case `p = B₃ε` of `exists_localisedForm_of_plaqDev`, in which the bound of the plaquettes is that of the minimal configuration. -/
theorem exists_localisedForm [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R), eMc ≤ e → 27 * S.L ^ eMc ≤ R * S.L ^ e →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {he' : eMc ≤ S.mT} (D' : DomainSeq S eMc he' 27) (W' : D'.Support K.eM₁ heM₁ K.R₂), (∀ i, D'.Ω i ⊆ D.Ω i) → W'.sites ⊆ W.sites → W'.sites ⊆ D.Ω n →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, b ∉ D.layerBonds i hi →
        IsNearEdge eMc n W'.sites ((S.cells i hi).centre b.2) ∨ IsNearEdge eMc n W'.sites ((S.cells i hi).centre (b.2 + unit _ b.1))) →
    ∀ {V : Data G S} {ε : ℝ}, 0 ≤ ε → ε ≤ c → IsRegularData hr D W.sites V ε →
    let 𝔱 := TransportRule.mean S hr hG
    let U := axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v V
    let F := U.extend V.background
    let V' := transportedData S hr 𝔱 (D.Ω (n + 1)) n hn (fieldAverage S hr (n + 1) hn F) (fieldAverage S hr n (Nat.le_of_succ_le hn) F)
    IsRegularData hr D' W'.sites V' K.a₁v ∧
      D'.HasLocalisedForm hr (Nat.le_of_succ_le hn) W'.sites (U.extend 1) ((axialMinimiser hr D' W'.sites hG 𝔱 K.a₀v K.a₁v V').extend 1) C δ (K.B₃ * ε) := by
  obtain ⟨e₀, R₀, H⟩ := exists_localisedForm_of_plaqDev hr hG L
  refine ⟨e₀, R₀, fun K hK hKe hKR => ?_⟩
  obtain ⟨eMc₀, H⟩ := H K hK hKe hKR
  refine ⟨max eMc₀ (K.R₂ + K.eM₁ + 3), fun eMc heMc => ?_⟩
  obtain ⟨c, C, δ, hc, hC, hδ, H⟩ := H eMc ((le_max_left _ _).trans heMc)
  refine ⟨min c K.a₁v, C, δ, lt_min hc K.a₁v_pos, hC, hδ, ?_⟩
  intro S hSL e he R _ D hle hRe heM₁ W n hn hΩ he' D' W' hsub hYW hYΩ hfirst V ε hε hεc hV 𝔱 U F V'
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_pos.le hε
  refine H hSL D hle hRe W hn hΩ D' W' hsub hYW hYΩ hfirst hε (hεc.trans (min_le_left _ _)) hBε le_rfl hV ?_
  subst hSL
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR' := K.twentyOne_mul_le_R₂
  have hpM : 1 ≤ S.L ^ K.eM₁ := pow_pos hLp _
  have he0 : K.R₂ + K.eM₁ + 3 ≤ eMc := (le_max_right _ _).trans heMc
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  -- the minimal configuration is regular on `W`
  have hreg : U ∈ regularFields D W.sites hG (K.B₃ * ε) := by
    have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc :=
      calc K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ K.R₂ * S.L ^ K.eM₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
        _ = S.L ^ (K.R₂ + K.eM₁) := (pow_add _ _ _).symm
        _ ≤ _ := hple (by omega)
    have hTen : 10 * S.L ^ K.eM₁ < S.L ^ S.mT := by
      have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
      calc 10 * S.L ^ K.eM₁ < S.L ^ 3 * S.L ^ K.eM₁ := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
        _ = S.L ^ (3 + K.eM₁) := (pow_add _ _ _).symm
        _ ≤ _ := hple (by omega)
    have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
    have hO : MinimalOrbit hr D W.sites hG K.a₀v K.a₁v K.B₃ :=
      hK D ⟨rfl, by omega, (hMc.trans (Nat.le_mul_of_pos_left _ (by omega))).trans hRe, hTen⟩ heM₁ W
    exact axialMinimiser_mem_regularFields (𝔱 := 𝔱) (le_trans (by omega) hRe) (W.containsLayerBlocks (le_trans (by omega) hRe) ((by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ hpM)))
      (W.containsΩOneBonds (by omega)) hO hε (hεc.trans (min_le_right _ _)) hV
  intro i hi b hb hbD h1 h2 j hj hj' y μ ρ hc hz
  refine plaqDev_extend_le_of_mem_regularFields D hG hBε hreg V.background (hj'.trans hn) (Finset.subset_inter (fun z hzc => ?_) hc)
  rcases Nat.eq_zero_or_pos j with rfl | h0
  swap
  · exact W.Ω_one_subset (D.Ω_anti h0 (hc hzc))
  obtain rfl : n = 0 := by omega
  -- one end of the bond lies in `Ω₁`
  have hi1 : i ≤ 1 := by
    by_contra h
    have h3 := (D'.mem_layerBonds.1 hb).1.imp (fun h' => D.Ω_anti (by omega : 0 + 2 ≤ i) (hsub i h')) fun h' => D.Ω_anti (by omega : 0 + 2 ≤ i) (hsub i h')
    rw [hΩ] at h3
    exact h3.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
  have hend : (S.cells i hi).centre b.2 ∈ D.Ω 1 ∨ (S.cells i hi).centre (b.2 + unit _ b.1) ∈ D.Ω 1 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · by_contra h
      rw [not_or] at h
      exact hbD (D.mem_layerBonds.2 ⟨Or.inl (by rw [D.Ω_zero]; exact Finset.mem_univ _), h.1, h.2⟩)
    · obtain rfl : i = 1 := by omega
      exact (D'.mem_layerBonds.1 hb).1.imp (fun h => hsub 1 h) fun h => hsub 1 h
  have hzb := hz z hzc
  rw [zero_add, pow_one] at hzb
  have hbb : dinf ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤ S.L :=
    ((CubeGrid.dinf_centre_add_unit_le (S.cells _ hi) b.2 b.1).trans (hple hi1)).trans_eq (pow_one _)
  have hRL : 3 * S.L ≤ K.R₂ * S.L ^ K.eM₁ * S.L := Nat.mul_le_mul_right _ ((by omega : 3 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ hpM))
  rcases hend with h | h
  · exact W.mem_of_dinf_le z _ h (hzb.trans (le_trans (by omega) hRL))
  · exact W.mem_of_dinf_le z _ h ((dinf_triangle z ((S.cells i hi).centre b.2) _).trans (le_trans (by omega) hRL))

end MinimiserConstants

end WilsonLoop

end CoreLean

end
