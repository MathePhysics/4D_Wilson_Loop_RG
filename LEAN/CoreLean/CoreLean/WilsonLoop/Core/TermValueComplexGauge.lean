module

public import CoreLean.WilsonLoop.Core.TermValueGauge
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The value of an old term at two complex readings of one configuration

Core, `def:term-pieces`(iii), and the remark on representatives after `def:evaluation-pairs`: a term is invariant under the gauge transformations with values in `G` at real arguments only. Two families of readings which are holomorphic on a connected set about zero, and which are transforms of each other by
transformations with values in `G` at the real parameters near zero, have equal values on the whole set.

If `W` and `W^{u e^κ}` are two readings of one complex configuration, with `u` in `G` and `e^{iyκ}` in `G` for real `y`, and `W_z` is a family which joins `W = W_i` to real configurations, the second family is `(W_z)^{u e^{-izκ}}`.

* `CoreTerm.termValue_eq_of_real_gauge_local`: the equality for one term which reads each family near every parameter, with a gauge field which may change along the family.
* `CoreTerm.ReadsAlong.termValue_eq_of_real_gauge`: the equality for one term which reads both families on the whole set.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {Sp : DensitySpaces N C}

/-- **The values of an old term along two families are equal, if the term reads each family near every parameter.** The gauge field of the pairs which a term of the second family reads is common on a neighbourhood only, and may change along the family. At the real parameters near zero the first family is real and the second is its transform by a gauge transformation with values in `G` (Core, `def:term-pieces`(iii)). -/
theorem termValue_eq_of_real_gauge_local {Dc : DensityCouplings N C} (ht : t.IsDensityTerm c Dc Sp) {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ}
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.E j hj).IsRegular G (Sp.regularPairs c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.Ec j hj).IsRegularAlong G (Sp.derivedOver j hj) (Ec₀ j) κc)
    {Y₁ : Finset (Site C.size)} {S : Set ℂ} (hSc : IsPreconnected S) (h0 : (0 : ℂ) ∈ S) {U U' : ℂ → Config N C.size} {r r' : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h h' : ℂ → ScaleForms N C.size}
    {F : ScaleForms N C.size} {p : t.Pending} (H : ∀ z ∈ S, ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ t.ReadsAlong c Sp Y₁ O U r h F p) (H' : ∀ z ∈ S, ∃ O : Set ℂ, IsOpen O ∧ z ∈ O ∧ t.ReadsAlong c Sp Y₁ O U' r' h' F p) (hFG : ∀ i μ x, F i μ x ∈ G.lie)
    (hreal : ∀ᶠ a : ℝ in 𝓝 0, ((∀ μ x, U (a : ℂ) μ x ∈ G.carrier) ∧ (∀ x, r (a : ℂ) x ∈ G.carrier) ∧ ∀ i μ x, h (a : ℂ) i μ x ∈ G.lie) ∧
      ∃ w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧ U' (a : ℂ) = (U (a : ℂ)).gauge w ∧ r' (a : ℂ) = w * r (a : ℂ) ∧
        ∀ i μ x, (μ, x) ∈ t.readBonds Y₁ i → h' (a : ℂ) i μ x = Ad (w x) (h (a : ℂ) i μ x))
    {τ : t.label.TermIdx} (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) {z : ℂ} (hz : z ∈ S) :
    (t.action.withPieceRotation (r' z)).termValue Dc (C.spacing 0 : ℂ) c.hG (U' z) F p (h' z) τ = (t.action.withPieceRotation (r z)).termValue Dc (C.spacing 0 : ℂ) c.hG (U z) F p (h z) τ := by
  have h₁ : AnalyticOnNhd ℂ (fun v : ℂ ↦ (t.action.withPieceRotation (r v)).termValue Dc (C.spacing 0 : ℂ) c.hG (U v) F p (h v) τ) S := fun v hv ↦ by
    obtain ⟨O, hO, hvO, HO⟩ := H v hv
    exact ReadsAlong.analyticOnNhd_termValue (V := ℂ) (Y₁ := Y₁) (S := O) (U := U) (r := r) (h := h) (F := F) (p := p) (τ := τ) ht hE hEc hO HO hτ hY v hvO
  have h₂ : AnalyticOnNhd ℂ (fun v : ℂ ↦ (t.action.withPieceRotation (r' v)).termValue Dc (C.spacing 0 : ℂ) c.hG (U' v) F p (h' v) τ) S := fun v hv ↦ by
    obtain ⟨O, hO, hvO, HO⟩ := H' v hv
    exact ReadsAlong.analyticOnNhd_termValue (V := ℂ) (Y₁ := Y₁) (S := O) (U := U') (r := r') (h := h') (F := F) (p := p) (τ := τ) ht hE hEc hO HO hτ hY v hvO
  -- the values agree at the real parameters near zero
  obtain ⟨O, hO, h0O, HO⟩ := H 0 h0
  obtain ⟨O', hO', h0O', HO'⟩ := H' 0 h0
  have hS₀ : ∀ᶠ a : ℝ in 𝓝 0, (a : ℂ) ∈ O ∩ O' := (Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero).eventually ((hO.inter hO').mem_nhds ⟨h0O, h0O'⟩)
  have heq : ∀ᶠ a : ℝ in 𝓝 0, (t.action.withPieceRotation (r' (a : ℂ))).termValue Dc (C.spacing 0 : ℂ) c.hG (U' (a : ℂ)) F p (h' (a : ℂ)) τ =
      (t.action.withPieceRotation (r (a : ℂ))).termValue Dc (C.spacing 0 : ℂ) c.hG (U (a : ℂ)) F p (h (a : ℂ)) τ := by
    filter_upwards [hS₀, hreal] with a ha hra
    obtain ⟨⟨hU, hr, hh⟩, w, hw, hUw, hrw, hhw⟩ := hra
    exact ReadsAlong.termValue_eq_of_gauge (V := ℂ) (V' := ℂ) (Y₁ := Y₁) (S := O) (S' := O') (U := U) (U' := U') (r := r) (r' := r') (h := h) (h' := h') (F := F) (p := p) ht hE hEc HO HO' (v := (a : ℂ)) ha.1 (v' := (a : ℂ)) ha.2
      hU hr hh hFG (w := w) hw hUw hrw hhw (τ := τ) hτ hY
  have hfreq : ∃ᶠ v in 𝓝[≠] (0 : ℂ), (t.action.withPieceRotation (r' v)).termValue Dc (C.spacing 0 : ℂ) c.hG (U' v) F p (h' v) τ =
      (t.action.withPieceRotation (r v)).termValue Dc (C.spacing 0 : ℂ) c.hG (U v) F p (h v) τ := by
    have hlim : Tendsto (fun a : ℝ ↦ (a : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with a ha using Complex.ofReal_ne_zero.2 ha⟩
    exact hlim.frequently (heq.filter_mono nhdsWithin_le_nhds).frequently
  exact h₂.eqOn_of_preconnected_of_frequently_eq h₁ hSc h0 hfreq hz

/-- **The values of an old term along two families of readings are equal** if at the real parameters near zero the first family is real and the second is its transform by a gauge transformation with values in `G`, which may depend on the parameter (Core, `def:term-pieces`(iii)). -/
theorem ReadsAlong.termValue_eq_of_real_gauge {Dc : DensityCouplings N C} (ht : t.IsDensityTerm c Dc Sp) {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ}
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.E j hj).IsRegular G (Sp.regularPairs c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.Ec j hj).IsRegularAlong G (Sp.derivedOver j hj) (Ec₀ j) κc)
    {Y₁ : Finset (Site C.size)} {S : Set ℂ} (hS : IsOpen S) (hSc : IsPreconnected S) (h0 : (0 : ℂ) ∈ S) {U U' : ℂ → Config N C.size} {r r' : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h h' : ℂ → ScaleForms N C.size}
    {F : ScaleForms N C.size} {p : t.Pending} (H : t.ReadsAlong c Sp Y₁ S U r h F p) (H' : t.ReadsAlong c Sp Y₁ S U' r' h' F p) (hFG : ∀ i μ x, F i μ x ∈ G.lie)
    (hreal : ∀ᶠ a : ℝ in 𝓝 0, ((∀ μ x, U (a : ℂ) μ x ∈ G.carrier) ∧ (∀ x, r (a : ℂ) x ∈ G.carrier) ∧ ∀ i μ x, h (a : ℂ) i μ x ∈ G.lie) ∧
      ∃ w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧ U' (a : ℂ) = (U (a : ℂ)).gauge w ∧ r' (a : ℂ) = w * r (a : ℂ) ∧
        ∀ i μ x, (μ, x) ∈ t.readBonds Y₁ i → h' (a : ℂ) i μ x = Ad (w x) (h (a : ℂ) i μ x))
    {τ : t.label.TermIdx} (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) {z : ℂ} (hz : z ∈ S) :
    (t.action.withPieceRotation (r' z)).termValue Dc (C.spacing 0 : ℂ) c.hG (U' z) F p (h' z) τ = (t.action.withPieceRotation (r z)).termValue Dc (C.spacing 0 : ℂ) c.hG (U z) F p (h z) τ :=
  termValue_eq_of_real_gauge_local (t := t) (c := c) (Sp := Sp) (Dc := Dc) (Y₁ := Y₁) (S := S) (U := U) (U' := U') (r := r) (r' := r') (h := h) (h' := h') (F := F) (p := p) ht hE hEc hSc h0
    (fun z' hz' ↦ ⟨S, hS, hz', H⟩) (fun z' hz' ↦ ⟨S, hS, hz', H'⟩) hFG hreal (τ := τ) hτ hY (z := z) hz

end CoreTerm

end CoreLean.WilsonLoop

end
