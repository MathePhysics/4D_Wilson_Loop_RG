module

public import CoreLean.SF2

/-!
# The bound `eq:step-field-block` of `lem:step-field`(i)

Core (`BALABAN_CORE.tex`) `lem:step-field`(i): for data `𝔟` on the bonds of the layer `n` whose
first ends are points of the layer `n`, the field `𝓗° = 𝓗_n(s; 𝔟) - 𝓗_n(s; 0)` satisfies at a
point `y` of the scale `j`
`‖𝓗°‖_y ≤ ⅕ η₀ ω_M^{max(0, n - j - 1)}`, `η₀ = 20 C₁₉ c₁(½, δ₅) e^{112κ₁} ‖𝔟‖_{∞,(-1)}`,
`ω_M = e^{-(27/2) δ₅ M}` (`eq:parameter-step-field`, `eq:step-field-block`).

The proof of the source takes the weighted distance `d(y, c'_-) ≥ R M max(0, n - j - 1)` of
`lem:distance`(ii), and `R M = 27 M` is the separation product of the sequence.  Here the bound is
stated with the separation product `R L^{m_M}` of the sequence: the decay per layer is
`exp(-½ δ₅ R L^{m_M})`, which is `ω_M` when `R L^{m_M} = 27 M`.  Upstream's
`WalkFamilies.step_field_sum_le` and `WalkFamilies.step_field_i` bound `R L^{m_M}` below by
`27 L^{m_M}` (from `27 ≤ R`), which on the sequence of the walks, of block size `M_w`, is the weaker
factor `ω_{M_w}`.

## Main statements

* `sum_exp_neg_dB_mul_le_of_card_le`, `step_field_sum_le_of_le_dist`: the sum of
  `eq:parameter-decay` over bonds at a distance (Core `eq:summation`).
* `sep_mul_sub_le_dB`: `lem:distance`(ii) with the truncated difference of the scales.
* `sum_exp_neg_dB_mul_le_of_layer`: the sum over the bonds of the layer `n`, with the decay
  `exp(-½ δ₅ R L^{m_M})^{max(0, n - j - 1)}`.
* `yNorm_paramField_sub_le`: `eq:step-field-block`.

## References

* Core `lem:distance`(ii), `eq:summation`, `prop:parameter-field`(v), `lem:step-field`(i),
  `eq:parameter-step-field`, `eq:step-field-block`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices

variable {N : ℕ} [NeZero N] {S : SeqDom}

/-- The norm `‖·‖_{∞,(-1)}` of the zero data vanishes. -/
@[simp]
theorem retainedTripleSetLayerNorm_zero (Z : Set (Tor (ellT S.L S.mT))) (w : Bp S → ℝ) :
    retainedTripleSetLayerNorm Z w (0 : retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ) =
      0 :=
  le_antisymm ((retainedTripleSetLayerNorm_le Z w _ le_rfl).2 fun _ ↦ by simp)
    (Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ by simp [h])

end CoreLean.WalkLocal

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The sums over the bonds -/

open Classical in
/-- **The sum of `eq:parameter-decay` for data at a distance** (Core `eq:summation`,
`eq:step-field-distance`, and the proof of `lem:boundary-field-first`, "The bound"): for data of
size `Bi` in the units at bonds whose first ends have the weighted distance of at least `D` from a
point `y`, at most `nb` of them at one point, half of the rate gives the factor `e^{-δ₅D/2}` and the
other half the sum over the bonds. -/
theorem sum_exp_neg_dB_mul_le_of_card_le {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hr : S.toContSeq.r1 (1 / 2) δ₅ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {ι : Type*}
    (bond : ι → SequenceIndex.LBond S) (F : Finset ι) (g : ι → ℝ) {nb : ℕ} (y : Bp S)
    (hnb : ∀ y', (F.filter fun i ↦ layerInitialCenter (bond i) = y').card ≤ nb)
    {Bi : ℝ} (hB0 : 0 ≤ Bi) (hB : ∀ i ∈ F, (bond i).ac * g i ≤ Bi) {D : ℝ}
    (hD : ∀ i ∈ F, D ≤ dB S (layerInitialCenter (bond i)) y) :
    ∑ i ∈ F, Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      nb * S.toContSeq.c1 (1 / 2) δ₅ * Bi * Real.exp (-(δ₅ / 2 * D)) := by
  have hterm : ∀ i ∈ F,
      Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
        Real.exp (-(δ₅ / 2 * D)) * Bi *
          Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := by
    intro i hi
    have hcomm : dB S y (layerInitialCenter (bond i)) = dB S (layerInitialCenter (bond i)) y :=
      S.dF_comm _ _
    rw [hcomm]
    set d := dB S (layerInitialCenter (bond i)) y
    have e : Real.exp (-(δ₅ * d)) = Real.exp (-(δ₅ / 2 * d)) * Real.exp (-(δ₅ / 2 * d)) := by
      rw [← Real.exp_add]; ring_nf
    have hω : Real.exp (-(δ₅ / 2 * d)) ≤ Real.exp (-(δ₅ / 2 * D)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hD i hi) (by positivity)))
    rw [e]
    calc Real.exp (-(δ₅ / 2 * d)) * Real.exp (-(δ₅ / 2 * d)) * (bond i).ac * g i
        = Real.exp (-(δ₅ / 2 * d)) * (Real.exp (-(δ₅ / 2 * d)) * ((bond i).ac * g i)) := by ring
      _ ≤ Real.exp (-(δ₅ / 2 * d)) * (Real.exp (-(δ₅ / 2 * D)) * Bi) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hB i hi) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right hω hB0)) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum := RetainedUnit.block_summation S (δ := δ₅ / 2) (by positivity)
    (by rw [show 2 * (δ₅ / 2) = δ₅ by ring]; exact hr) y
  rw [show 2 * (δ₅ / 2) = δ₅ by ring] at hsum
  have hω0 : 0 ≤ Real.exp (-(δ₅ / 2 * D)) * Bi := mul_nonneg (Real.exp_pos _).le hB0
  calc _ ≤ ∑ i ∈ F, Real.exp (-(δ₅ / 2 * D)) * Bi *
          Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := Finset.sum_le_sum hterm
    _ = Real.exp (-(δ₅ / 2 * D)) * Bi * ∑ y' : Bp S,
          ∑ i ∈ F.filter (fun i ↦ layerInitialCenter (bond i) = y'),
            Real.exp (-(δ₅ / 2 * dB S y (layerInitialCenter (bond i)))) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ = Real.exp (-(δ₅ / 2 * D)) * Bi * ∑ y' : Bp S,
          ((F.filter fun i ↦ layerInitialCenter (bond i) = y').card : ℝ) *
            Real.exp (-(δ₅ / 2 * dB S y y')) := by
        congr 1
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ Real.exp (-(δ₅ / 2 * D)) * Bi * ∑ y' : Bp S, nb * Real.exp (-(δ₅ / 2 * dB S y y')) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ ↦
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnb y') (Real.exp_pos _).le) hω0
    _ ≤ Real.exp (-(δ₅ / 2 * D)) * Bi * (nb * S.toContSeq.c1 (1 / 2) δ₅) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum nb.cast_nonneg) hω0
    _ = _ := by ring

/-- The sum over the bonds of a layer whose first ends have the weighted distance of at least `D`
from a point `y` (Core, `eq:step-field-distance`). -/
theorem step_field_sum_le_of_le_dist (hRM : S.L ≤ S.R * S.L ^ S.mM) {δ₅ : ℝ} (hδ : 0 < δ₅)
    (hr : S.toContSeq.r1 (1 / 2) δ₅ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {ι : Type*}
    (bond : ι → SequenceIndex.LBond S) (hinj : Function.Injective bond) (n : ℕ) (F : Finset ι)
    (g : ι → ℝ)
    (hlayer : ∀ i ∈ F, (bond i).scale = n) {Bi : ℝ} (hB0 : 0 ≤ Bi)
    (hB : ∀ i, (bond i).ac * g i ≤ Bi) (y : Bp S) {D : ℝ}
    (hD : ∀ i ∈ F, D ≤ dB S (layerInitialCenter (bond i)) y) :
    ∑ i ∈ F, Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      4 * S.toContSeq.c1 (1 / 2) δ₅ * Bi * Real.exp (-(δ₅ / 2 * D)) := by
  classical
  refine mod_cast sum_exp_neg_dB_mul_le_of_card_le hδ hr bond F g (nb := 4) y (fun y' ↦ ?_) hB0
    (fun i _ ↦ hB i) hD
  have hsub : (F.filter fun i ↦ layerInitialCenter (bond i) = y').map ⟨bond, hinj⟩ ⊆
      Finset.univ.filter fun c : SequenceIndex.LBond S ↦
        layerInitialCenter c = y' ∧ c.scale = n := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hc
    have hi' := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2, hlayer i hi'.1⟩
  have := (Finset.card_le_card hsub).trans (fiber_scale_card_le hRM y' n)
  rwa [Finset.card_map] at this

/-- **`lem:distance`(ii)** (Core) with the truncated difference of the scales: a point `y'` of the
scale `n` lies at the weighted distance of at least `R L^{m_M} max(0, n - j - 1)` from a point `y`
of the scale `j` (`WalkFamilies.dB_ge_layers`). -/
theorem sep_mul_sub_le_dB (hL : 2 ≤ S.L) (y y' : Bp S) :
    ((S.R * S.L ^ S.mM : ℕ) : ℝ) * ((S.toDomSeq.sc y'.1 - S.toDomSeq.sc y.1 - 1 : ℕ) : ℝ) ≤
      dB S y' y := by
  have h := dB_ge_layers hL y y'
  rw [show dB S y y' = dB S y' y from S.dF_comm _ _] at h
  rcases le_or_gt (S.toDomSeq.sc y.1 + 1) (S.toDomSeq.sc y'.1) with hj | hj
  · rwa [Nat.sub_sub, Nat.cast_sub hj, Nat.cast_add, Nat.cast_one, ← sub_sub]
  · rw [show S.toDomSeq.sc y'.1 - S.toDomSeq.sc y.1 - 1 = 0 by omega, Nat.cast_zero, mul_zero]
    exact S.dF_nonneg _ _

open Classical in
/-- **The sum of `eq:parameter-decay` over the bonds of the layer `n`** (Core, the proof of
`lem:step-field`(i)): for data of size `Bi` in the units at bonds of the layer `n` whose first ends
are points of the layer `n`, the weighted sum at a point `y` of the scale `j` is at most
`4 c₁(½, δ₅) Bi exp(-½ δ₅ R L^{m_M})^{max(0, n - j - 1)}`.  With `R L^{m_M} = 27 M` the factor is
`ω_M = e^{-(27/2) δ₅ M}`.  This is upstream's `WalkFamilies.step_field_sum_le` with the separation
product kept, without the bound `27 ≤ R`, and without the sign of the data; it is the general form
of upstream's `WalkFamilies.rows_decay_le`, the same sum with `g = ‖𝔟‖` and
`Bi = ‖𝔟‖_{∞,(-1)}`, which keeps the rate as well. -/
theorem sum_exp_neg_dB_mul_le_of_layer (hL : 2 ≤ S.L) (hRM : S.L ≤ S.R * S.L ^ S.mM) {δ₅ : ℝ}
    (hδ : 0 < δ₅) (hr : S.toContSeq.r1 (1 / 2) δ₅ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {ι : Type*}
    [Fintype ι] (bond : ι → SequenceIndex.LBond S) (hinj : Function.Injective bond) (n : ℕ)
    (g : ι → ℝ) (hlayer : ∀ i, g i ≠ 0 →
      (bond i).scale = n ∧ S.toDomSeq.sc (layerInitialCenter (bond i)).1 = n)
    {Bi : ℝ} (hB0 : 0 ≤ Bi) (hB : ∀ i, (bond i).ac * g i ≤ Bi) (y : Bp S) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0),
        Real.exp (-(δ₅ * dB S (layerInitialCenter (bond i)) y)) * (bond i).ac * g i ≤
      4 * S.toContSeq.c1 (1 / 2) δ₅ * Bi *
        Real.exp (-(1 / 2 * δ₅ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))) ^
          (n - S.toDomSeq.sc y.1 - 1) := by
  have h := step_field_sum_le_of_le_dist hRM hδ hr bond hinj n
    (Finset.univ.filter fun i ↦ g i ≠ 0) g
    (fun i hi ↦ (hlayer i (Finset.mem_filter.1 hi).2).1) hB0 hB y
    (D := ((S.R * S.L ^ S.mM : ℕ) : ℝ) * ((n - S.toDomSeq.sc y.1 - 1 : ℕ) : ℝ))
    fun i hi ↦ (hlayer i (Finset.mem_filter.1 hi).2).2 ▸ sep_mul_sub_le_dB hL y _
  refine h.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-! ### The bound of the field -/

variable [NeZero N] {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
  Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The bound `eq:step-field-block`** (Core `lem:step-field`(i)), in the setting of
`prop:parameter-field` (`PFConclusions`, `δ₅ = θ/2`): for data `𝔟` vanishing except on bonds of the
layer `n` whose first ends are points of the layer `n`, with `a_c ‖𝔟(c)‖ ≤ B_𝔟`, the field
`𝓗° = 𝓗_n(s; 𝔟) - 𝓗_n(s; 0)` satisfies at a point `y` of the scale `j`
`‖𝓗°‖_y ≤ ⅕ η₀ exp(-½ δ₅ R L^{m_M})^{max(0, n - j - 1)}`,
`η₀ = 20 C₁₉ c₁(½, δ₅) e^{112κ₁} B_𝔟`.  The factor is `ω_M = e^{-(27/2) δ₅ M}` of
`eq:parameter-step-field` when the separation product `R L^{m_M}` is `27 M`; the natural-number
subtraction is the `max(0, ·)`.  Upstream's `WalkFamilies.step_field_i` has the weaker factor
`exp(-(27/2) δ₅ L^{m_M})`. -/
theorem yNorm_paramField_sub_le {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (SequenceIndex.LBond S → Mat) →L[ℂ] F1}
    {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hC : 0 ≤ C₁₉) (hL : 2 ≤ S.L) (hθ : 0 < θ)
    (hr : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ) (v : Q4) (hv : LieCQuad G v)
    (hanti : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := S) m n Yc σ) (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    (𝔟 : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat) (h𝔟l : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ ↦ 1) 𝔟 ≤ c₁₂)
    (hlayer : ∀ c, 𝔟 c ≠ 0 → c.val.scale = n ∧ S.toDomSeq.sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb) (hBb : ∀ c, c.val.ac * ‖𝔟 c‖ ≤ Bb) (y : Bp S) :
    yNorm (Quad.move U v).U β
        ((paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v)
          𝔟).val -
        (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v)
          0).val) y ≤
      1 / 5 * (20 * C₁₉ * S.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * Bb) *
        Real.exp (-(1 / 2 * (θ / 2) * ((S.R * S.L ^ S.mM : ℕ) : ℝ))) ^
          (n - S.toDomSeq.sc y.1 - 1) := by
  classical
  obtain ⟨-, -, -, -, hdecay, -, -⟩ := hPF σ hσ U t v hv hanti hadm ht
  have hc₁₂ : 0 ≤ c₁₂ := (mul_nonneg (Real.exp_pos _).le
    (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) 𝔟)).trans h𝔟s
  have hd := hdecay 𝔟 0 h𝔟l (fun _ ↦ (G.lieCSubmodule hG).zero_mem) h𝔟s
    (by simpa using hc₁₂) y
  have hsum := sum_exp_neg_dB_mul_le_of_layer hL (L_le_RM hR) (half_pos hθ) hr
    (fun c : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) ↦ c.val) Subtype.val_injective n
    (fun c ↦ ‖𝔟 c‖) (fun c hc ↦ hlayer c (by simpa using hc)) hBb0 hBb y
  simp only [Pi.zero_apply, sub_zero, ne_eq] at hd
  simp only [ne_eq, norm_eq_zero] at hsum
  refine hd.trans ((mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_)
  ring

end CoreLean.WilsonLoop

end
