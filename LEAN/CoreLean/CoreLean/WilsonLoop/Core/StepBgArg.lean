module

public import CoreLean.WilsonLoop.Core.StepSetParts

@[expose] public section

/-!
# The arguments of a step at a background

Core, the proof of `thm:step-density`: the backgrounds of a step, with their currents, the trivial rotation, and the boundary fields, are among the arguments at which the new
boundary terms are defined.

* `isStepArg_ofBackground`: a gauge field with small plaquettes and a small current is an argument of a step, with trivial forms.
* `represents_normal_ofBackground`: the representative of the normal form of the argument.
* `stepRep_ofBackground`, `mem_stepSet_ofBackground`: a background has the bounds of a step, and its arguments lie in the set `stepSet`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ} {P : Type*} {S : SeqDom} {Y W : Finset (Site (SequenceAverages.N0 S))}

/-- **A gauge field with small plaquettes and a small current is an argument of a step**: the forms `A'`, `K`, `ψ` vanish, and `p` is the current. -/
theorem isStepArg_ofBackground {Yt Ys : Set (Tor (ellT S.L S.mT))} (hY : Ys ⊆ Yt) {βd t n' γ₀ : ℝ} (hn : 0 ≤ n') (hγ : 0 ≤ γ₀) (htγ : t ≤ γ₀) {U : Config N (SequenceAverages.N0 S)}
    (hpl : ∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ t * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2)
    (hcu : ∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S Yt) μ x → vectorBlockSpacing S x ^ 3 * ‖_root_.CoreLean.current (aC S) hG U μ x‖ ≤ t) :
    IsStepArg hG S Yt Ys βd t n' γ₀ U 0 0 0 (_root_.CoreLean.current (aC S) hG U) where
  plaq := hpl
  current := hcu
  vector := FormBoundOn.of_norm fun x _ => by
    have h1 : (fun μ => (0 : Form1 N (SequenceAverages.N0 S)) μ x) = 0 := rfl
    have h2 : (fun q : Fin 4 × Fin 4 => Transports.gradU (aC S) U (0 : Form1 N (SequenceAverages.N0 S)) q x) = 0 := funext fun q => by simp [Transports.gradU, Dfw, Ad]
    rw [h1, h2, norm_zero, norm_zero, mul_zero, mul_zero, add_zero]
    exact hn
  second := localSize_of_p U βd hγ _ fun x _ μ hI => (hcu μ x (WalkFamilies.isInteriorBond_mono (preimage_mono hY) hI)).trans htγ

/-- **The representative of the normal form** of the argument of a background: the boundary fields are cut to the bonds where they are read. -/
theorem represents_normal_ofBackground (hle : G.carrier ≤ G.complexified) {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ z, U μ z ∈ G.carrier)
    (h : Fin j → Form1 N (SequenceAverages.N0 S)) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))) :
    (RepArgs.ofBackground hG (aC S) U fun l μ x => if (μ, x) ∈ Rb l then h l μ x else 0).Represents G (aC S) W
      (BdArgs.normal W Rb ((PairOn.ofCurrent (aC S) hG Y U, 1, h) : BdArgs N (SequenceAverages.N0 S) j Y)) := by
  have k := RepArgs.represents_ofBackground (hG := hG) (a := aC S) (W := W) (Y := Y) (h := h) hU hle
  exact ⟨k.U_mem, k.A_mem, k.K_mem, k.ψ_mem, k.p_mem, k.skew, k.small, fun b hb => (ite_eq_left hb).trans (k.eq_U b hb),
    fun b hb hi => (ite_eq_left ⟨hb, hi⟩).trans (k.eq_J b hb hi), funext fun x => (ite_self _).symm, rfl⟩

variable {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ θ : ℝ} {Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin j → ℝ} {g φ₁ φ₂ : ℝ} {i : Fin j}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))} {𝒬 : Set (PairOn N Y)} {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)}
  {F : ScaleForms N (SequenceAverages.N0 S)} {p : P} {U : Config N (SequenceAverages.N0 S)} {h : Fin j → Form1 N (SequenceAverages.N0 S)}

/-- **A background has the bounds of a step.** -/
theorem stepRep_ofBackground (hle : G.carrier ≤ G.complexified) (hU : ∀ μ z, U μ z ∈ G.carrier) (hh : ∀ l μ z, h l μ z ∈ G.lieC)
    (harg : IsStepArg hG S Yt Ys βd t n' γ₀ U 0 0 0 (_root_.CoreLean.current (aC S) hG U)) (hθ : 0 ≤ θ) (hδ : δ i ≤ 1 / 32) (hF : StepOuter G g φ₁ φ₂ i (Bo i) Nb F)
    (hhδ : ∀ e ∈ Bo i, ‖h i e.1 e.2‖ < δ i) {𝒟' : Set (RepArgs N (SequenceAverages.N0 S) j)}
    (h𝒟 : ∀ᶠ z in 𝓝 ((RepArgs.ofBackground hG (aC S) U h).coords hG), (RepArgs.ofBackground hG (aC S) U h).ofCoords z ∈ 𝒟') :
    StepRep hG S Yt Ys βd t n' γ₀ θ Bo δ g i 𝒟' F (RepArgs.ofBackground hG (aC S) U h) where
  base := RepArgs.isBase_ofBackground hU
  forms := ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun μ z => current_mem_lieC _ hG (fun μ z => hle (hU μ z)) μ z⟩
  field_mem := hh
  arg := harg
  bonds e he := by
    have k : ‖(RepArgs.ofBackground hG (aC S) U h).field i e‖ < δ i := by
      rw [RepArgs.field_ofBackground]
      exact hhδ e he
    exact ⟨⟨hF.mem e he, hF.small e he, k.trans_le hδ⟩, adBound_one (by linarith only [hθ]), k.le⟩
  near := h𝒟

/-- **The arguments which a background represents lie in the set of the arguments of a step** with larger numbers. -/
theorem mem_stepSet_ofBackground (hGc : IsClosed G.mats) (hh : ∀ l μ z, h l μ z ∈ G.lieC)
    (harg : IsStepArg hG S Yt Ys βd t n' γ₀ U 0 0 0 (_root_.CoreLean.current (aC S) hG U)) {ε : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hF : StepOuter G g φ₁ φ₂ i (Bo i) Nb F)
    (hhδ : ∀ l, ∀ e ∈ Bo l, ‖h l e.1 e.2‖ < δ l)
    (h𝒟 : ∀ᶠ z in 𝓝 ((RepArgs.ofBackground hG (aC S) U h).coords hG), (RepArgs.ofBackground hG (aC S) U h).ofCoords z ∈ 𝒟 F p)
    {s : BdArgs N (SequenceAverages.N0 S) j Y} (hs : (RepArgs.ofBackground hG (aC S) U h).Represents G (aC S) W s) (hJ : ∀ b, s.1.J b ∈ G.lieC) (hq : s.1 ∈ 𝒬) :
    s ∈ stepSet hG S W Yt Ys βd t (n' + ε) (γ₀ + ε) θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟 F p := by
  refine mem_stepSet (θ := 0) hGc hε le_rfl hθ hF ⟨hJ, _, hs, harg, fun _ => G.complexified.one_mem, hh, fun l e he => ⟨adBound_one (add_zero (1 : ℝ)).ge, ?_⟩, h𝒟⟩ hq
  rw [RepArgs.field_ofBackground]
  exact hhδ l e he

end CoreLean.WilsonLoop

end
