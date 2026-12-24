module

public import CoreLean.BoxData2
public import CoreLean.LABox5

@[expose] public section

/-! # The sizes of the box data along the lines `t𝐀'`, and `boxInt_map` from them

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, the constituents of the third kind; the hypotheses
of `boxInt_map` on the sizes and the differentiabilities.
* `boxB_line_sizes`: `lem:box-data`(i), (ii) (`boxB_sizes`) along the segment `t𝐀`, `t ∈ [0, 1]`: if `𝐀`, `𝔥` have values in
  `𝔤^c` and `a_j‖𝐀‖ ⩽ α`, `a_j‖𝔥‖ ⩽ γ` on the bonds of `Z`, `α + γ ⩽ c₀`, then `B^Z` is differentiable at `t𝐀`, its values
  lie in `𝔤^c`, and `‖B^Z(t𝐀)‖_∞ ⩽ K₀(α + γ)` (the bounds of `t𝐀` are those of `𝐀`, `|t| ⩽ 1`).
* `dataL_projL_of_mem`, `norm_projL_of_mem`: for data with values in `𝔤^c`, `ι(projL B) = B` and `‖projL B‖ = ‖B‖`.
* `boxInt_map_sized`: `boxInt_map` with its hypotheses on the sizes and the differentiabilities replaced by the
  conclusions of `boxB_line_sizes` in the two settings, a radius `ρ < r`, and the differentiability of the box functions
  on the closed ball of the radius `ρ`.
* `boxB_line_sizes`, `dataL_projL_of_mem`, `norm_projL_of_mem`, `boxInt_map_sized`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  SequenceOperators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:box-data` along the segment `t𝐀`** (see the module documentation). -/
theorem boxB_line_sizes (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ K₀ : ℝ, 0 < c₀ ∧ 0 ≤ K₀ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k),
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ Gg.lieC) → (∀ μ x, h μ x ∈ Gg.lieC) →
    ∀ {α γ : ℝ}, 0 ≤ γ → 0 < α → α + γ ≤ c₀ →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖A μ x‖ ≤ α) →
      (∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖h μ x‖ ≤ γ) →
      ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • A) ∧
        (∀ cb, boxB Q Z j hj h ((t : ℂ) • A) cb ∈ Gg.lieC) ∧ ‖boxB Q Z j hj h ((t : ℂ) • A)‖ ≤ K₀ * (α + γ) := by
  obtain ⟨c₀, K₀, hc₀, hK₀, hS⟩ := boxB_sizes Gg hG hGc R₀ P₀ hP₀
  refine ⟨c₀, K₀, hc₀, hK₀, ?_⟩
  intro S Q hSL hSame hϱ hM Z j hj1 hj hZ h A hAl hhl α γ hγ hα hαγ hAb hhb t ht
  have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hAt : ∀ μ x, ((t : ℂ) • A) μ x ∈ Gg.lieC := fun μ x => (Gg.lieCSubmodule hG).smul_mem (t : ℂ) (hAl μ x)
  have hbt : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → sp S.L S.k j * ‖((t : ℂ) • A) μ x‖ ≤ α := fun μ x hx => by
    show sp S.L S.k j * ‖(t : ℂ) • A μ x‖ ≤ α
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht1) hsp.le).trans (hAb μ x hx)
  obtain ⟨hd, hl, hn, -, -⟩ := hS S Q hSL hSame hϱ hM hj1 hj hZ h ((t : ℂ) • A) ((t : ℂ) • A) hAt hAt hhl hγ hα le_rfl
    hαγ hbt hbt hhb
  exact ⟨hd, hl, hn⟩

omit [NeZero N] in
/-- For data with values in `𝔤^c`, `ι(projL B) = B`. -/
lemma dataL_projL_of_mem {Gg : GaugeGroup N} (hG : Gg.LieInput) (T : SeqDom) (B : LBond T → Mat)
    (hB : ∀ cb, B cb ∈ Gg.lieC) : dataL hG T (projL hG B) = B := by
  funext cb
  rw [dataL_apply, projL_apply']
  exact lieCProj_coe hG (hB cb)

omit [NeZero N] in
/-- For data with values in `𝔤^c`, `‖projL B‖ = ‖B‖`. -/
lemma norm_projL_of_mem {Gg : GaugeGroup N} (hG : Gg.LieInput) (T : SeqDom) (B : LBond T → Mat)
    (hB : ∀ cb, B cb ∈ Gg.lieC) : ‖projL hG B‖ = ‖B‖ := by
  rw [← norm_dataL hG T (projL hG B), dataL_projL_of_mem hG T B hB]

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput}

variable [G.DirFixed]

/-- **`boxInt_map` from the sizes of the box data** (see the module documentation). -/
theorem boxInt_map_sized {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X) (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T')
    -- the box functions
    (F : (LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG) → ℂ)
    (F' : (LBond (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') → Gg.lieCSubmodule hG) → ℂ) (r : ℝ)
    (hF : ∀ y : LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG, ‖dataL hG (zoneT G.S Q Z j hj) y‖ < r →
      zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) (dataL hG (zoneT G.S Q Z j hj) y) =
        dataL hG (zoneT G.S Q Z j hj) y →
      F' (projL hG (G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' (dataL hG (zoneT G.S Q Z j hj) y))) = F y)
    -- the forms
    (h Ap δA : Form1 N (SequenceAverages.N0 G.S)) (h' Ap' δA' : Form1 N (SequenceAverages.N0 G.S'))
    (hhA : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      h' μ (G.τ.map x) = h μ x ∧ Ap' μ (G.τ.map x) = Ap μ x ∧ δA' μ (G.τ.map x) = δA μ x)
    -- the sizes and the differentiabilities
    (ρ : ℝ) (hρr : ρ < r)
    (hB1 : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) ∧
      (∀ cb, boxB Q Z j hj h ((t : ℂ) • Ap) cb ∈ Gg.lieC) ∧ ‖boxB Q Z j hj h ((t : ℂ) • Ap)‖ ≤ ρ)
    (hB2 : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h') ((t : ℂ) • Ap') ∧
      (∀ cb, boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h' ((t : ℂ) • Ap') cb ∈ Gg.lieC) ∧
      ‖boxB (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' h' ((t : ℂ) • Ap')‖ ≤ ρ)
    (hFd : ∀ y, ‖y‖ ≤ ρ → DifferentiableAt ℂ F y) (hFd' : ∀ y, ‖y‖ ≤ ρ → DifferentiableAt ℂ F' y) :
    boxInt (Q.transport G.S' G.hL hSmM hmcS) Z' hj' F' h' Ap' δA' = boxInt Q Z hj F h Ap δA :=
  G.boxInt_map Q hj hj' hSmM hmcS Z Z' hW hWW hΩ hΩX hmM hsm hsm' hrad F F' r hF h Ap δA h' Ap' δA' hhA
    (fun t ht => by
      obtain ⟨-, hl, hn⟩ := hB1 t ht
      rw [dataL_projL_of_mem hG _ _ hl]
      exact lt_of_le_of_lt hn hρr)
    (fun t ht => (hB1 t ht).1) (fun t ht => (hB2 t ht).1)
    (fun t ht => hFd _ (by
      obtain ⟨-, hl, hn⟩ := hB1 t ht
      rw [norm_projL_of_mem hG _ _ hl]
      exact hn))
    (fun t ht => hFd' _ (by
      obtain ⟨-, hl, hn⟩ := hB2 t ht
      rw [norm_projL_of_mem hG _ _ hl]
      exact hn))

end WGrid
end GridMaps
end CoreLean

end
