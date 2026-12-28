module

public import CoreLean.LocalUnitsCommInputs
public import CoreLean.VWL
public import CoreLean.VW3d1

@[expose] public section

/-! # `lem:vertex-walks`, terms (e): the hypotheses of `eq:vertex-weights` at a site

BALABAN_CORE.tex, proof of `lem:vertex-walks`, first paragraph and terms (e) (l. 10181, 10195–10199). At a quadruple
small on `□̃⁹` the plaquettes there satisfy `‖𝐔(∂p) − 1‖ ≤ (1/16)(a₀/a_j)²` and the transports along one bond at most
double norms; with `curv_D1`, `curv_kappa` this gives the curvature factor `Φ = a_j^{-2}` of `VWHypL`.
* `vwhypL_of`: `VWHypL` from the values near `x`, the plaquettes at `x` and `x − e_μ − e_ν` (`δ ≤ 1/4`), and the
  transports of the links near `x`, with `Φ = |a|^{-2}·16δ`;
* `dinf_sub_unit_le`, `near1_dinf`: the sites near `x` are within `1` of it;
* `site_links_plaq`: at `Φ ∈ QSmall G c 9 □`, `640c ≤ 1`, and a site `x` whose `2`-neighbourhood lies in `□̃⁹`, the
  transports of the links near `x` at most double norms and the plaquettes at `x` and `x − e_μ − e_ν` satisfy
  `‖𝐔(∂p) − 1‖ ≤ (1/16)(a₀/a_j)²`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Builder

variable {n : ℕ} [NeZero n]

/-- **`VWHypL` from local data**, with the curvature factor `Φ = |a|^{-2}·16δ` (`curv_D1`, `curv_kappa`). -/
theorem vwhypL_of (a : ℂ) (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) (ψ : Form0 N n)
    (p : Form1 N n) (x : Site n) {P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hP : ∀ μ, ‖p μ x‖ ≤ P)
    (hK : ∀ μ ν z, near1 x z → ‖K μ ν z‖ ≤ Kb)
    (hK2 : ∀ μ ν ρ σ, ‖K ρ σ (x - unit n μ - unit n ν)‖ ≤ Kb)
    (hψ : ∀ z, near1 x z → ‖ψ z‖ ≤ Ψ)
    (hA : ∀ μ z, near1 x z → ‖A μ z‖ ≤ ΛA)
    (hl₀ : ∀ z, near1 x z → ‖l₂ z‖ ≤ Λ₀)
    (hl₂ : ∀ μ ν, ‖l₂ (x - unit n μ - unit n ν)‖ ≤ Λ₀ ∧ ‖l₂ (x + unit n μ + unit n ν)‖ ≤ Λ₀)
    (hl₁ : ∀ μ z, near1 x z → ‖Dfw a U μ l₂ z‖ ≤ Λ₁ ∧ ‖Dbw a U μ l₂ z‖ ≤ Λ₁)
    (hdA : ∀ μ ν, ‖Dfw a U μ (A ν) x‖ ≤ ΛdA ∧ ‖Dbw a U μ (A ν) x‖ ≤ ΛdA)
    (hLap : ‖Lap a U l₂ x‖ ≤ ΛR)
    (hPl : ∀ μ ν, ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ δ ∧
      ‖((plaq U μ ν (x - unit n μ - unit n ν) : GLN) : Mat) - 1‖ ≤ δ)
    (hT : ∀ μ z (Z : Mat), (near1 x z ∨ near1 x (z + unit n μ)) →
      ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR ((‖a‖ ^ 2)⁻¹ * (16 * δ)) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hPl 0 0).1
  have hc0 : 0 ≤ (‖a‖ ^ 2)⁻¹ * (16 * δ) := by positivity
  refine ⟨hP, hK, hψ, hA, hl₀, hl₁, hdA, hLap, fun μ ν => ?_, fun μ ν Z => ?_,
    fun μ ν => ⟨(hl₂ μ ν).1, fun ρ σ => hK2 μ ν ρ σ⟩, hT⟩
  · have h := curv_D1 a U μ ν x (hPl μ ν).1 hδ (fun Z => (hT ν x Z (Or.inl (near1_self x))).1)
      (fun Z => (hT μ (x + unit n ν) Z (Or.inl (near1_add x ν))).1) l₂
    refine h.trans ?_
    have := (hl₂ μ ν).2
    calc (‖a‖ ^ 2)⁻¹ * (16 * δ * ‖l₂ (x + unit n μ + unit n ν)‖)
        = (‖a‖ ^ 2)⁻¹ * (16 * δ) * ‖l₂ (x + unit n μ + unit n ν)‖ := by ring
      _ ≤ (‖a‖ ^ 2)⁻¹ * (16 * δ) * Λ₀ := mul_le_mul_of_nonneg_left this hc0
  · have e1 : x - unit n μ - unit n ν + unit n ν = x - unit n μ := by abel
    have h := curv_kappa a U μ ν x (hPl μ ν).2 hδ
      (fun Z => (hT ν (x - unit n μ - unit n ν) Z (Or.inr (by rw [e1]; exact near1_sub x μ))).2)
      (fun Z => (hT μ (x - unit n μ - unit n ν + unit n ν) Z (Or.inl (by rw [e1]; exact near1_sub x μ))).2) Z
    exact h.trans (le_of_eq (by ring))

end Builder

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)

lemma dinf_sub_unit_le (x : Fine) (μ : Fin 4) : Blocks.dinf (x - unit _ μ) x ≤ 1 := by
  have := dinf_add_unit (x - unit _ μ) μ
  rw [sub_add_cancel, Blocks.dinf_comm] at this
  exact this

lemma near1_dinf {x z : Fine} (h : near1 x z) : Blocks.dinf z x ≤ 1 := by
  rcases h with rfl | ⟨μ, rfl | rfl⟩
  · exact dinf_self_le_one _
  · exact dinf_add_unit x μ
  · exact dinf_sub_unit_le x μ

/-- **The links and plaquettes near a site** of a quadruple small on `□̃⁹`: the transports of the links near `x` at
most double norms (`qSmall_Ad_le`) and the plaquettes at `x` and `x − e_μ − e_ν` satisfy `‖𝐔(∂p) − 1‖ ≤
(1/16)(a₀/a_j)²` (`retained_vector_commutator_plaquette`), if the sites within `2` of `x` lie in `□̃⁹`. -/
theorem site_links_plaq {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) {q : Cube S hM hR}
    {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q) (x : Fine) (hR9 : ∀ p, Blocks.dinf p x ≤ 2 → p ∈ enl q 9) :
    (∀ μ z (Z : Mat), (near1 x z ∨ near1 x (z + unit _ μ)) →
      ‖Ad (Φ.U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Φ.U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
    (∀ μ ν, ‖((plaq Φ.U μ ν x : GLN) : Mat) - 1‖ ≤ 1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2 ∧
      ‖((plaq Φ.U μ ν (x - unit _ μ - unit _ ν) : GLN) : Mat) - 1‖ ≤
        1 / 16 * (SequenceAverages.a0 S / sp S.L S.k q.1) ^ 2) := by
  have hc4 : c ≤ 1 / 4 := by linarith
  have h2 : ∀ z w : Fine, Blocks.dinf z x ≤ 1 → Blocks.dinf w z ≤ 1 → w ∈ enl q 9 := fun z w hz hw => by
    apply hR9
    have := Blocks.dinf_triangle w z x
    omega
  have h1 : ∀ z : Fine, Blocks.dinf z x ≤ 1 → z ∈ enl q 9 := fun z hz => hR9 z (by omega)
  refine ⟨fun μ z Z hz => ?_, fun μ ν => ?_⟩
  · rcases hz with hz | hz
    · have hzx := near1_dinf hz
      exact qSmall_Ad_le hc4 hΦ (h1 z hzx) (h2 z _ hzx (dinf_add_unit z μ)) Z
    · have hzx := near1_dinf hz
      have hz' : Blocks.dinf z (z + unit _ μ) ≤ 1 := by
        have := dinf_sub_unit_le (z + unit _ μ) μ
        rwa [add_sub_cancel_right] at this
      exact qSmall_Ad_le hc4 hΦ (h2 _ z hzx hz') (h1 _ hzx) Z
  · obtain ⟨α, α₁, hα, hα₁, hαc, hsm⟩ := hΦ
    have hS := smallOn_of_smallCfg hsm
    have hsum : α + α₁ ≤ c := hαc.le
    have hx0 : Blocks.dinf x x ≤ 1 := dinf_self_le_one x
    constructor
    · exact retained_vector_commutator_plaquette hG Φ.U hα hα₁ hS hsum hc μ ν x (h1 x hx0)
        (h1 _ (dinf_add_unit x μ)) (h1 _ (dinf_add_unit x ν))
        (h2 _ _ (dinf_add_unit x μ) (dinf_add_unit _ ν))
    · set z := x - unit _ μ - unit _ ν
      have e1 : z + unit _ μ = x - unit _ ν := by simp only [z]; abel
      have e2 : z + unit _ ν = x - unit _ μ := by simp only [z]; abel
      have e3 : z + unit _ μ + unit _ ν = x := by simp only [z]; abel
      have hz : Blocks.dinf z (x - unit _ μ) ≤ 1 := dinf_sub_unit_le _ ν
      refine retained_vector_commutator_plaquette hG Φ.U hα hα₁ hS hsum hc μ ν z
        (h2 _ _ (dinf_sub_unit_le x μ) hz) ?_ ?_ ?_
      · rw [e1]; exact h1 _ (dinf_sub_unit_le x ν)
      · rw [e2]; exact h1 _ (dinf_sub_unit_le x μ)
      · rw [e3]; exact h1 x hx0

end WalkFamilies
end CoreLean

end
