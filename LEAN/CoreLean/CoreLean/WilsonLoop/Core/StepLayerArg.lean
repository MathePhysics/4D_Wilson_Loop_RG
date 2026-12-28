module

public import CoreLean.WilsonLoop.Core.StepArgBounds
public import CoreLean.WilsonLoop.Core.ArgLayerPair
public import CoreLean.WilsonLoop.Core.ArgOuterField
public import CoreLean.WilsonLoop.Core.StepArgRotation

@[expose] public section

/-!
# The outer field of a domain at the arguments with the bounds of a step

Core, `prop:boundary-potentials-pairs`: the potential of a domain `Y'` is formed at the field `B + a_{Y'}(x)`, where `a_{Y'}(x)` is the part of the outer field of the
arguments `x` on the bonds of `𝖻^*_n` in `Y'`. For the arguments with the bounds of a step (`boundedArgs`) this field is small, and the pair of the arguments has the bounds
which `prop:localised-action`(vi) asks for, if the zone of the bounds contains `Y'`.

* `smallAt_of_mem_boundedArgs`, `isFieldArg_of_boundedArgs`: the outer field is a field of the arguments.
* `norm_cutOuterFd_le`, `cutOuterFd_eq_zero`: its size, and its bonds.
* `isLayerArg_cutOuterFd`: the arguments of the layer potential of the domain.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField
  WalkFamilies PairConcrete GridMaps WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ} {P : Type*}

section Field

variable {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ θ g φ₁ φ₂ ϑ : ℝ} {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin j → ℝ} {i : Fin j}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)}
  {F : ScaleForms N (SequenceAverages.N0 S)} {p : P} {Sc Tc Bw Rc : Set (Bd S n)} {x : RepArgs N (SequenceAverages.N0 S) j}
  {Y D An : Finset (Site (SequenceAverages.N0 S))}

local notation "𝒜" => boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟

theorem smallAt_of_mem_boundedArgs (hδ : δ i ≤ 1 / 32) (hx : x ∈ 𝒜 F p) {e : Fin 4 × Site (SequenceAverages.N0 S)} (he : e ∈ Bo i) : x.SmallAt hG g i F e :=
  ⟨hx.1.mem e he, hx.1.small e he, (hx.2.2.2.1 i e he).2.trans_le hδ⟩

/-- **The part of the outer field on a set of bonds is a field of the arguments** on the arguments with the bounds of a step. -/
theorem isFieldArg_of_boundedArgs (hg : 0 < g) (hδ : δ i ≤ 1 / 32) (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hY : ∀ b ∈ Rc, b ∈ Bw → (fineRec hmw hC b).2 ∈ Y)
    (hR : ∀ b ∈ Rc, b ∈ Bw → b ∈ Sc → fineRec hmw hC b ∈ Rb i) :
    IsFieldArg (S := S) hG Y D Rb An F (𝒜 F p) (fun x => x.cutOuterFd hG hmw hC g ϑ Sc Tc Bw Rc i F) :=
  isFieldArg_cutOuterFd hg (fun _ hx b _ h2 => smallAt_of_mem_boundedArgs hδ hx (hBw b h2)) (fun _ hx _ _ _ => hx.2.2.2.2 _ _ _) hY hR

/-- The part of the outer field on `Rc` vanishes off `Rc`. -/
theorem cutOuterFd_eq_zero {μ : Fin 4} {y : Site (nn (hS S) S.mT S.k n)} (h : (μ, y) ∉ Rc) : x.cutOuterFd hG hmw hC g ϑ Sc Tc Bw Rc i F μ y = 0 := ite_eq_right h

/-- **The size of the outer field** at the arguments with the bounds of a step. -/
theorem norm_cutOuterFd_le (hg : 0 < g) (hδ : δ i ≤ 1 / 32) (hδ0 : 0 ≤ δ i) (hφ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hx : x ∈ 𝒜 F p)
    (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)) : ‖x.cutOuterFd hG hmw hC g ϑ Sc Tc Bw Rc i F μ y‖ ≤ (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) := by
  have hB : 0 ≤ 1 + θ := by linarith only [hθ]
  have hg' : 0 ≤ g⁻¹ := (inv_pos.2 hg).le
  by_cases h : (μ, y) ∈ Rc ∧ (μ, y) ∈ Bw
  · have he := hBw _ h.2
    have k := hx.2.2.2.1 i _ he
    refine (congrArg norm (RepArgs.cutOuterFd_of_mem h.1 h.2 x)).trans_le ((RepArgs.norm_outerAt_le hg (smallAt_of_mem_boundedArgs hδ hx he) hB k.1).trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add (hx.1.far _ he) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k.2.le hg') (by norm_num))) hB
  · refine (congrArg norm (RepArgs.cutOuterFd_of_notMem h x)).trans_le ?_
    rw [norm_zero]
    positivity

end Field

section Layer

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {Yt Ys : Set 𝒢.Tr} {t n' γ₀ θ g φ₁ φ₂ ϑ εf t₁ : ℝ} {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {δ : Fin j → ℝ} {i : Fin j}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {𝒟 : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)}
  {F : ScaleForms N (SequenceAverages.N0 𝒢.S)} {p : P} {Sc Tc Bw Rc R : Set (Bd 𝒢.S n)} {Y D An : Finset (Site (SequenceAverages.N0 𝒢.S))} {Y' : Set 𝒢.Tr}

/-- **The arguments with the bounds of a step are arguments of the layer potential of `Y'`**, with the part of the outer field on a set `Rc` of bonds of `𝖻^*_n`: if the
sets of the bounds contain `Y'^∼ ∩ W`, the sites of `Y'^∼ ∩ W` lie in `D`, and the field is below the threshold `ε^f`. -/
theorem isLayerArg_cutOuterFd (hg : 0 < g) (hδ : δ i ≤ 1 / 32) (hδ0 : 0 ≤ δ i) (hφ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hβ : 0 ≤ 𝒢.Q.βd) (ht₁ : 0 < t₁)
    (hBw : ∀ b ∈ Bw, fineRec hmw hC b ∈ Bo i) (hR : R ⊆ 𝒢.bs) (hRc : Rc ⊆ 𝒢.bs)
    (h1 : tilde 𝒢.S 𝒢.side Y' ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Yt) (h2 : tilde 𝒢.S 𝒢.side Y' ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Ys)
    (hD : ∀ y, 𝒢.S.ef y ∈ tilde 𝒢.S 𝒢.side Y' → y ∈ 𝒢.Wp → y ∈ D)
    (hY : ∀ b ∈ Rc, b ∈ Bw → (fineRec hmw hC b).2 ∈ Y) (hRb : ∀ b ∈ Rc, b ∈ Bw → b ∈ Sc → fineRec hmw hC b ∈ Rb i)
    (hεf : g * (t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i))) ≤ εf) :
    IsLayerArg (𝒢 := 𝒢) Y' t n' γ₀ g εf Y D Rb An F (boundedArgs hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 F p)
      (fun x => x.cutOuterFd hG hmw hC g ϑ Sc Tc Bw Rc i F) R t₁ where
  field := isFieldArg_of_boundedArgs hg hδ hBw hY hRb
  sites := hD
  bonds := hR
  arg _ hx _ _ := hx.2.2.1.mono hβ h1 h2
  fld x hx hb hl B hB := by
    refine ⟨fun μ y h => ?_, fun μ y => ?_, ?_⟩
    · exact (congrArg₂ (· + ·) (hB.2.1 μ y fun h' => h (hR h')) (cutOuterFd_eq_zero fun h' => h (hRc h'))).trans (add_zero 0)
    · exact (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC (hB.1 μ y))
        ((isFieldArg_of_boundedArgs (ϑ := ϑ) (Tc := Tc) (D := D) (An := An) hg hδ hBw hY hRb).mem x hx hb hl μ y)
    · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hg) hεf
      have h0 : 0 < t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) := by
        have hg' : 0 ≤ g⁻¹ := (inv_pos.2 hg).le
        positivity
      exact (pi_norm_lt_iff h0).2 fun μ => (pi_norm_lt_iff h0).2 fun y =>
        (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hB.2.2 μ y) (norm_cutOuterFd_le hg hδ hδ0 hφ hθ hBw hx μ y))

end Layer

end CoreLean.WilsonLoop

end
