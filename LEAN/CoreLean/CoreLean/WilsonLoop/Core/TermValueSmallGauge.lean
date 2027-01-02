module

public import CoreLean.WilsonLoop.Core.TermValueComplexGauge

/-!
# The value of an old term at a complex configuration and at its transforms

Core, `def:term-pieces`(iii), and the remark on representatives after `def:evaluation-pairs`. Let `W = U_{z₁}` be joined to real configurations by a family `U_z` which the term reads, and let `g(ζ)` be gauge transformations with values in `G` at the real `ζ` near zero. If the term reads the transforms of the family
by `g(ζ)` for small real `ζ`, and the transforms of the one configuration `W` for `ζ` in a connected open set, then its values at `W^{g(ζ)}` and at `W` are equal on this set. For `g(ζ) = u e^{iζκ}` with a small `κ` the second family consists of twisted pairs over `W`.

* `CoreTerm.termValue_gauge_eq_of_real_gauge`: the equality for one term.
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

/-- **The value of an old term at a complex configuration does not change under the transformations `g(ζ)`**, which have values in `G` at the real `ζ` near zero (Core, `def:term-pieces`(iii)). -/
theorem termValue_gauge_eq_of_real_gauge {Dc : DensityCouplings N C} (ht : t.IsDensityTerm c Dc Sp) {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ}
    (hE : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.E j hj).IsRegular G (Sp.regularPairs c j hj) (E₀ j) κ)
    (hEc : ∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (Dc.Ec j hj).IsRegularAlong G (Sp.derivedOver j hj) (Ec₀ j) κc)
    {Y₁ : Finset (Site C.size)} {S O : Set ℂ} (hSc : IsPreconnected S) (h0 : (0 : ℂ) ∈ S) (hOc : IsPreconnected O) (h0O : (0 : ℂ) ∈ O)
    {U : ℂ → Config N C.size} {r : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : ℂ → ScaleForms N C.size} {F : ScaleForms N C.size} {p : t.Pending} (hFG : ∀ i μ x, F i μ x ∈ G.lie) {g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ∀ z ∈ S, ∃ O' : Set ℂ, IsOpen O' ∧ z ∈ O' ∧ t.ReadsAlong c Sp Y₁ O' U r h F p)
    (hreal : ∀ᶠ a : ℝ in 𝓝 0, (∀ μ x, U (a : ℂ) μ x ∈ G.carrier) ∧ (∀ x, r (a : ℂ) x ∈ G.carrier) ∧ ∀ i μ x, h (a : ℂ) i μ x ∈ G.lie)
    (hg : ∀ᶠ a : ℝ in 𝓝 0, ∀ x, g (a : ℂ) x ∈ G.carrier)
    (Hg : ∀ᶠ a : ℝ in 𝓝 0, ∀ z ∈ S, ∃ O' : Set ℂ, IsOpen O' ∧ z ∈ O' ∧ t.ReadsAlong c Sp Y₁ O' (fun z' ↦ (U z').gauge (g (a : ℂ))) (fun z' ↦ g (a : ℂ) * r z') (fun z' i μ x ↦ Ad (g (a : ℂ) x) (h z' i μ x)) F p)
    {z₁ : ℂ} (hz₁ : z₁ ∈ S) (H₁ : ∀ ζ ∈ O, ∃ O' : Set ℂ, IsOpen O' ∧ ζ ∈ O' ∧ t.ReadsAlong c Sp Y₁ O' (fun ζ' ↦ (U z₁).gauge (g ζ')) (fun ζ' ↦ g ζ' * r z₁) (fun ζ' i μ x ↦ Ad (g ζ' x) (h z₁ i μ x)) F p)
    {τ : t.label.TermIdx} (hτ : τ ∈ t.action.termIdx t.label) (hY : t.action.readSupport τ ⊆ Y₁) {ζ : ℂ} (hζ : ζ ∈ O) :
    (t.action.withPieceRotation (g ζ * r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG ((U z₁).gauge (g ζ)) F p (fun i μ x ↦ Ad (g ζ x) (h z₁ i μ x)) τ =
      (t.action.withPieceRotation (r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG (U z₁) F p (h z₁) τ := by
  -- the values at the real parameters `ζ` near zero, by continuation in `z`
  have hstep : ∀ᶠ a : ℝ in 𝓝 0, (t.action.withPieceRotation (g (a : ℂ) * r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG ((U z₁).gauge (g (a : ℂ))) F p (fun i μ x ↦ Ad (g (a : ℂ) x) (h z₁ i μ x)) τ =
      (t.action.withPieceRotation (r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG (U z₁) F p (h z₁) τ := by
    filter_upwards [hg, Hg] with a hga Hga
    have hra : ∀ᶠ a' : ℝ in 𝓝 0, ((∀ μ x, U (a' : ℂ) μ x ∈ G.carrier) ∧ (∀ x, r (a' : ℂ) x ∈ G.carrier) ∧ ∀ i μ x, h (a' : ℂ) i μ x ∈ G.lie) ∧
        ∃ w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧ (U (a' : ℂ)).gauge (g (a : ℂ)) = (U (a' : ℂ)).gauge w ∧ g (a : ℂ) * r (a' : ℂ) = w * r (a' : ℂ) ∧
          ∀ i μ x, (μ, x) ∈ t.readBonds Y₁ i → Ad (g (a : ℂ) x) (h (a' : ℂ) i μ x) = Ad (w x) (h (a' : ℂ) i μ x) :=
      hreal.mono fun a' ha' ↦ ⟨ha', g (a : ℂ), hga, rfl, rfl, fun i μ x _ ↦ rfl⟩
    exact termValue_eq_of_real_gauge_local (t := t) (c := c) (Sp := Sp) (Dc := Dc) (Y₁ := Y₁) (S := S) (U := U) (U' := fun z' ↦ (U z').gauge (g (a : ℂ))) (r := r) (r' := fun z' ↦ g (a : ℂ) * r z') (h := h)
      (h' := fun z' i μ x ↦ Ad (g (a : ℂ) x) (h z' i μ x)) (F := F) (p := p) ht hE hEc hSc h0 H Hga hFG hra (τ := τ) hτ hY (z := z₁) hz₁
  -- continuation in `ζ`
  have han : AnalyticOnNhd ℂ (fun ζ' : ℂ ↦ (t.action.withPieceRotation (g ζ' * r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG ((U z₁).gauge (g ζ')) F p (fun i μ x ↦ Ad (g ζ' x) (h z₁ i μ x)) τ) O := fun v hv ↦ by
    obtain ⟨O', hO', hvO', HO'⟩ := H₁ v hv
    exact ReadsAlong.analyticOnNhd_termValue (V := ℂ) (Y₁ := Y₁) (S := O') (U := fun ζ' ↦ (U z₁).gauge (g ζ')) (r := fun ζ' ↦ g ζ' * r z₁) (h := fun ζ' i μ x ↦ Ad (g ζ' x) (h z₁ i μ x)) (F := F) (p := p) (τ := τ) ht hE hEc hO' HO' hτ hY v hvO'
  have hfreq : ∃ᶠ v in 𝓝[≠] (0 : ℂ), (t.action.withPieceRotation (g v * r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG ((U z₁).gauge (g v)) F p (fun i μ x ↦ Ad (g v x) (h z₁ i μ x)) τ =
      (t.action.withPieceRotation (r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG (U z₁) F p (h z₁) τ := by
    have hlim : Tendsto (fun a : ℝ ↦ (a : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with a ha using Complex.ofReal_ne_zero.2 ha⟩
    exact hlim.frequently (hstep.filter_mono nhdsWithin_le_nhds).frequently
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (t.action.withPieceRotation (r z₁)).termValue Dc (C.spacing 0 : ℂ) c.hG (U z₁) F p (h z₁) τ) O := fun _ _ ↦ analyticAt_const
  exact han.eqOn_of_preconnected_of_frequently_eq hc hOc h0O hfreq hζ

end CoreTerm

end CoreLean.WilsonLoop

end
