module

public import CoreLean.UnitInverseWalksT
public import CoreLean.BlockExtensionFinal

@[expose] public section

/-! # `lem:unit-inverse-walks`(i), the extension: the pairs `(e^{ia₀t𝐁}, 0)`

BALABAN_CORE.tex, l. 10757. `lem:block-extension`(d) gives, at a pair admissible for `𝔔'_Γ` on `□̃^{R_W+9}`, a gauge
transformation `v` and a form `𝐁` (written through its exponent `a₀𝐁`, as in `SmallWith`) with
`a_n‖𝐁‖ + a_n²‖∇_{id}𝐁‖ ≤ b` at every bond. The configurations `𝐔_t = e^{ia₀t𝐁}` are then good pairs for the family of
`lem:unit-form-walks`, for `|t| ≤ t₀` and `2t₀b` below the thresholds:

* `qsmall_of_bounds`: if every cube of the Dirichlet domain has an index `j ≤ n` (`index_le_of_InD` for the walk
  sequence), a form with `a_n‖𝐁‖ ≤ b₁` and `a_n²‖∇_{id}𝐁‖ ≤ b₂` gives a configuration `e^{ia₀𝐁}` which is small on every
  `□̃^m` with `α = 0`, `α₁ = b₁ + b₂` (`smallWith_one`, with `a_j ≤ a_n`);
* `adm_QGam_of_bounds`: so `(e^{ia₀𝐁}, 0)` is admissible for `𝔔_Γ` if `b₁ + b₂` lies below `c_cube`, `c_E`, `c_Γ`;
* `walkConfig_of_bounds`: if the sequence has no domain of the index `n + 2`, `e^{ia₀𝐁}` is as in `thm:walks` with
  `U₀ = id`, `α₀ = 0` and the regularity constant `max(Lb₁, L²b₂)` (`reg_of_cut`), if `Lb₁ + L²b₂ ≤ a_w`;
* `bounds_smul`: the bounds of `t𝐁` are `|t|` times those of `𝐁`, and `bounds_of_sum` splits the bound of
  `lem:block-extension`(d). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **A configuration `e^{ia₀𝐁}` is small on every cube of an index at most `n`.** -/
lemma qsmall_of_bounds (G : GaugeGroup N) {n : ℕ} {B : Form1 N (SequenceAverages.N0 S)} (hB : ∀ μ x, B μ x ∈ G.lieC)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hv1 : ∀ μ x, (S.L : ℝ) ^ n * ‖B μ x‖ ≤ b₁)
    (hv2 : ∀ ν μ x, ((S.L : ℝ) ^ n) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ b₂) {c : ℝ} (hc : b₁ + b₂ < c)
    (q : Cube S hM hR) (hq : (q.1 : ℕ) ≤ n) (m : ℕ) :
    Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B) 0 ∈ QSmall G c m q := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp : (S.L : ℝ) ^ (q.1 : ℕ) ≤ (S.L : ℝ) ^ n := pow_le_pow_right₀ hL1 hq
  have hp0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := by positivity
  refine ⟨0, b₁ + b₂, le_rfl, by positivity, by linarith, 1, B, fun μ x _ _ => rfl,
    smallWith_one G hB hb₁ hb₂ (fun μ x _ => ?_) (fun ν μ' x _ _ => ?_)⟩
  · exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans (hv1 μ x)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hp 2) (norm_nonneg _)).trans (hv2 ν μ' x)

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (RW : ℕ)

include hD in
/-- **`(e^{ia₀𝐁}, 0)` is admissible for `𝔔_Γ`** if every cube of the domain has an index at most `n` and
`b₁ + b₂` lies below `c_cube`, `c_E` and `c_Γ`. -/
lemma adm_QGam_of_bounds (G : GaugeGroup N) {n : ℕ}
    (hidx : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q → (q.1 : ℕ) ≤ n)
    {B : Form1 N (SequenceAverages.N0 S)} (hB : ∀ μ x, B μ x ∈ G.lieC) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hv1 : ∀ μ x, (S.L : ℝ) ^ n * ‖B μ x‖ ≤ b₁)
    (hv2 : ∀ ν μ x, ((S.L : ℝ) ^ n) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ b₂) {ccube cE cGam : ℝ} (RX : ℕ)
    (hcc : b₁ + b₂ < ccube) (hcE : b₁ + b₂ < cE) (hcG : b₁ + b₂ < cGam) :
    Admissible hD RW (QGam (hM := hM) (hR := hR) G ccube cE RX cGam) Set.univ
      (Quad.ofPair (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B) 0) := by
  intro q r hq _ _
  have hs := fun (c : ℝ) (h : b₁ + b₂ < c) (m : ℕ) =>
    qsmall_of_bounds (hM := hM) (hR := hR) G hB hb₁ hb₂ hv1 hv2 h q (hidx q hq) m
  unfold QGam QY
  by_cases h0 : r = 0
  · subst h0
    simp only [ite_true]
    exact ⟨⟨hs ccube hcc 9, hs cE hcE 9⟩, hs cGam hcG 9⟩
  · simp only [h0, ite_false]
    by_cases h1 : r = RX
    · simp only [h1, ite_true]
      exact hs cE hcE (RX + 9)
    · simp only [h1, ite_false]
      exact Set.mem_univ _

omit hD in
/-- **`e^{ia₀𝐁}` is as in `thm:walks`** with `U₀ = id`, `α₀ = 0`, if the sequence has no domain of the index `n + 2`
and `Lb₁ + L²b₂ ≤ a_w`. -/
lemma walkConfig_of_bounds [NeZero N] (G : GaugeGroup N) {n : ℕ} (hΩ : ∀ x, S.ef x ∉ S.Ω (n + 2))
    {B : Form1 N (SequenceAverages.N0 S)} (hB : ∀ μ x, B μ x ∈ G.lieC) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hv1 : ∀ μ x, (S.L : ℝ) ^ n * ‖B μ x‖ ≤ b₁)
    (hv2 : ∀ ν μ x, ((S.L : ℝ) ^ n) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ b₂) {aw : ℝ}
    (haw : (S.L : ℝ) * b₁ + (S.L : ℝ) ^ 2 * b₂ ≤ aw) :
    WalkConfig G S ΩD aw (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B) := by
  have hreg := reg_of_cut (E := SFBounds.nearD S (S.ef ⁻¹' ΩD)) (Z := Set.univ) hb₁ hb₂ (fun x _ => hΩ x)
    (fun μ x h => absurd (Set.mem_univ x) h) hv1 (fun μ ν x => hv2 μ ν x)
  have hm0 : 0 ≤ max ((S.L : ℝ) * b₁) ((S.L : ℝ) ^ 2 * b₂) := le_max_of_le_left (by positivity)
  refine ⟨1, 0, B, max ((S.L : ℝ) * b₁) ((S.L : ℝ) ^ 2 * b₂), le_rfl, fun _ _ => G.carrier.one_mem,
    regWide_one G _ _, fun μ x _ => hB μ x, hm0, hreg, fun μ x _ => rfl, ?_,
    fun μ x => G.complexified.mul_mem (Subgroup.subset_closure ⟨B μ x, hB μ x, rfl⟩) G.complexified.one_mem⟩
  rw [mul_zero, zero_add]
  refine (max_le ?_ ?_).trans haw
  · have : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 * b₂ := by positivity
    linarith
  · have : (0 : ℝ) ≤ (S.L : ℝ) * b₁ := by positivity
    linarith

omit hD in
/-- **The bounds of `t𝐁`** are `|t|` times those of `𝐁`. -/
lemma bounds_smul {n : ℕ} {B : Form1 N (SequenceAverages.N0 S)} {b₁ b₂ : ℝ}
    (hv1 : ∀ μ x, (S.L : ℝ) ^ n * ‖B μ x‖ ≤ b₁)
    (hv2 : ∀ ν μ x, ((S.L : ℝ) ^ n) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ b₂) (t : ℂ) :
    (∀ μ x, (S.L : ℝ) ^ n * ‖(t • B) μ x‖ ≤ ‖t‖ * b₁) ∧
      ∀ ν μ x, ((S.L : ℝ) ^ n) ^ 2 * ‖(t • B) ν (x + unit _ μ) - (t • B) ν x‖ ≤ ‖t‖ * b₂ := by
  refine ⟨fun μ x => ?_, fun ν μ x => ?_⟩
  · rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
    have := mul_le_mul_of_nonneg_left (hv1 μ x) (norm_nonneg t)
    linarith [this]
  · simp only [Pi.smul_apply]
    rw [← smul_sub, norm_smul]
    have := mul_le_mul_of_nonneg_left (hv2 ν μ x) (norm_nonneg t)
    linarith [this]

omit hD in
/-- **The bound of `lem:block-extension`(d) split** into the value and the difference. -/
lemma bounds_of_sum {n : ℕ} {B : Form1 N (SequenceAverages.N0 S)} {b : ℝ}
    (h : ∀ μ ν x, (S.L : ℝ) ^ n * ‖B μ x‖ + ((S.L : ℝ) ^ n) ^ 2 * ‖B μ (x + unit _ ν) - B μ x‖ ≤ b) :
    (∀ μ x, (S.L : ℝ) ^ n * ‖B μ x‖ ≤ b) ∧
      ∀ ν μ x, ((S.L : ℝ) ^ n) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤ b := by
  have hp : (0 : ℝ) ≤ (S.L : ℝ) ^ n := by positivity
  refine ⟨fun μ x => ?_, fun ν μ x => ?_⟩
  · have h1 := h μ 0 x
    have : 0 ≤ ((S.L : ℝ) ^ n) ^ 2 * ‖B μ (x + unit _ 0) - B μ x‖ := by positivity
    linarith
  · have h1 := h ν μ x
    have : 0 ≤ (S.L : ℝ) ^ n * ‖B ν x‖ := by positivity
    linarith

end WalkFamilies
end CoreLean

end
