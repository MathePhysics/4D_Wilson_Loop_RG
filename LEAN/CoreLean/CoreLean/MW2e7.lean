module

public import CoreLean.LB1
public import CoreLean.MW2e6

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the quadruples at the first and last cubes of a term

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv) (l. 10421, 10441): a quadruple admissible for `𝔔_X` on `X(ω)` lies in
`𝔔_X(□, r)` at every cube `(□, r)` of `ω`. At the first cube of a term `𝒯_κ`, whose radius is `0` or `R_X`, it is small on
`□̃⁹` with `α + α₁ < c_E` (the second bound of `eq:average-kernels` there); at the last cube, of radius `0`, it is small
on `□̃⁹` with `α + α₁ < c_cube` and its second entry has the size `< γ` of `𝔔^γ_v(□)`.
* `RWalk.adm_cube`, `qSmall_mono_m`, `qxt_first_small`, `qxt_last`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **Admissibility at a cube of the walk**: `Φ ∈ 𝔔(□, r)` for every cube `(□, r)` of `ω`. -/
lemma RWalk.adm_cube (ω : RWalk hD RW) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Φ : Quad S N}
    (h : Admissible hD RW 𝔔 ω.X Φ) {c : Cube S hM hR × ℕ} (hc : c ∈ ω.cubes) : Φ ∈ 𝔔 c.1 c.2 := by
  have hsub : enl c.1 (c.2 + 9) ⊆ ω.X := by
    intro x hx
    unfold RWalk.X
    exact Set.mem_iUnion₂.2 ⟨c, hc, hx⟩
  exact h c.1 c.2 (ω.mem c hc).1 (ω.mem c hc).2 hsub

/-- **Smallness on a larger enlargement implies it on a smaller one.** -/
lemma qSmall_mono_m {G : GaugeGroup N} {c : ℝ} {m n : ℕ} (hnm : n ≤ m) {q : Cube S hM hR} {Φ : Quad S N}
    (h : Φ ∈ QSmall G c m q) : Φ ∈ QSmall G c n q := by
  obtain ⟨α, α₁, h1, h2, h3, U0, B, hUB, hSW⟩ := h
  have hsub := enl_mono q hnm
  exact ⟨α, α₁, h1, h2, h3, U0, B, fun μ x hx hx' => hUB μ x (hsub hx) (hsub hx'),
    smallWith_subset hsub hSW⟩


/-- **At the first cube of a term**: a quadruple of `𝔔_X(□, r)`, `r ∈ {0, R_X}`, is small on `□̃⁹` with `c_E`. -/
lemma qxt_first_small {G : GaugeGroup N} {ccube cE γ β : ℝ} {RX : ℕ} {q : Cube S hM hR} {r : ℕ}
    (hr : r = 0 ∨ r = RX) {Φ : Quad S N} (h : Φ ∈ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q r) :
    Φ ∈ QSmall G cE 9 q := by
  have h1 := h.1
  unfold QY at h1
  rcases hr with rfl | rfl
  · simp only [↓reduceIte] at h1
    exact h1.2
  · by_cases h0 : r = 0
    · subst h0
      simp only [↓reduceIte] at h1
      exact h1.2
    · simp only [h0, ↓reduceIte] at h1
      exact qSmall_mono_m (by omega) h1

/-- **At the last cube of a term** (radius `0`): small on `□̃⁹` with `c_cube`, and the size of the second entry `< γ`. -/
lemma qxt_last {G : GaugeGroup N} {ccube cE γ β : ℝ} {RX : ℕ} {q : Cube S hM hR} {Φ : Quad S N}
    (h : Φ ∈ QXT (hM := hM) (hR := hR) G ccube cE RX γ β q 0) :
    Φ ∈ QSmall G ccube 9 q ∧ vxSize q β Φ < γ := by
  have h2 := h.2
  unfold QvT at h2
  simp only [↓reduceIte] at h2
  exact h2

end WalkFamilies
end CoreLean

end
