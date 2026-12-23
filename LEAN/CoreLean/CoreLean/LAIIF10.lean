import CoreLean.LACriticalGrid
import CoreLean.LP5n
import CoreLean.LASpaceTransport
import CoreLean.LAPairPush

/-! # The transformation `v` between the critical pairs of two settings

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps ("so the critical pair and the transports `T` are
carried"), read through `lem:layer-pair`(v): the critical pairs of charts of corresponding configurations in the two
settings satisfy `((𝐔'^Y)^{w'})(τb) = ((𝐔^Y)^{w_B})(b)` at the bonds of the support (`critical_grid`). In the second setting
let `𝐔_t` be a configuration with `𝐔_t(τb) = 𝐔^Y(b)` and `w_t` a transformation with `w_t(τx) = w_B(x)` (the transported
critical configuration and transformation), and `v = w'⁻¹w_t`. Then, as in the proof of (v) within one setting
(`chart_v_config`, `chart_v_current`, `chart_v_exp`, `chart_v_bound`):
* `𝐔'^Y = (𝐔_t)^v` on the bonds of the support of the second setting (`grid_v_config`);
* `J(𝐔'^Y) = Ad_v J(𝐔_t)` at its interior bonds, `v` having its values in `G^c` (`grid_v_current`);
* `v = e^{iμ}` with `μ ∈ 𝔤^c`, `‖μ‖ ⩽ 6t`, and `‖v − id‖ ⩽ 3t`, when `‖w_B − id‖, ‖w' − id‖ ⩽ t ⩽ 1/128` and `−i log w_B`,
  `−i log w'` lie in `𝔤^c` (`grid_v_exp`, `grid_v_bound`; the bounds are those of `lem:layer-pair`(i) in each setting).
These are the hypotheses `hcrit`, `hcur`, `hgv` of the comparison of the fourth terms within the second setting
(`VpairQ_fourth_concrete4`) between the chart of the second setting and the transported data.
* `grid_v_config`, `grid_v_current`, `grid_v_exp`, `grid_v_bound`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  SequenceOperators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable {G : WGrid}

/-- The bonds of the image of a subset of `X̂` are the images of its bonds. -/
lemma bond_pre {Yf : Set (Site (SequenceAverages.N0 G.T))} {Yf' : Set (Site (SequenceAverages.N0 G.T'))}
    (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' Yf = Yf') {μ : Fin 4} {y : Site (SequenceAverages.N0 G.T')}
    (hy : y ∈ bondsOf Yf' μ) : ∃ x, x ∈ bondsOf Yf μ ∧ G.τ.map x = y := by
  rw [← hZZ] at hy
  obtain ⟨x, hx, rfl⟩ := hy.1
  exact ⟨x, (supportBond_map_iff hZX (hZX hx) μ).1 hy, rfl⟩

omit [NeZero N] in
/-- **`𝐔'^Y = (𝐔_t)^v` on the bonds of the support** (see the module documentation). -/
theorem grid_v_config {Yf : Set (Site (SequenceAverages.N0 G.T))} {Yf' : Set (Site (SequenceAverages.N0 G.T'))}
    (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' Yf = Yf')
    (C : Config N (SequenceAverages.N0 G.T)) (w : Site (SequenceAverages.N0 G.T) → Matˣ)
    (C' Ct : Config N (SequenceAverages.N0 G.T')) (w' wt : Site (SequenceAverages.N0 G.T') → Matˣ)
    (hg : ∀ μ x, x ∈ bondsOf Yf μ → (C'.gauge w') μ (G.τ.map x) = (C.gauge w) μ x)
    (hCt : ∀ μ x, x ∈ bondsOf Yf μ → Ct μ (G.τ.map x) = C μ x)
    (hwt : ∀ x ∈ Yf, wt (G.τ.map x) = w x) (μ : Fin 4) (y : Site (SequenceAverages.N0 G.T'))
    (hy : y ∈ bondsOf Yf' μ) :
    C' μ y = (Ct.gauge fun z => (w' z)⁻¹ * wt z) μ y := by
  obtain ⟨x, hx, rfl⟩ := bond_pre hZX hZZ hy
  have hplus : G.τ.map (x + unit _ μ) = G.τ.map x + unit _ μ := G.map_add_unitZ (hZX hx.1) (hZX hx.2)
  have h := hg μ x hx
  simp only [Config.gauge] at h ⊢
  rw [← hplus, hCt μ x hx, hwt x hx.1, hwt _ hx.2]
  have e : C' μ (G.τ.map x) = (w' (G.τ.map x))⁻¹ *
      (w' (G.τ.map x) * C' μ (G.τ.map x) * (w' (G.τ.map (x + unit _ μ)))⁻¹) * w' (G.τ.map (x + unit _ μ)) := by
    group
  rw [e, hplus, h, ← hplus]
  group

/-- **`J(𝐔'^Y) = Ad_v J(𝐔_t)` at the interior bonds of the support** (see the module documentation). -/
theorem grid_v_current {Gg : GaugeGroup N} (hG : Gg.LieInput) {Yf : Set (Site (SequenceAverages.N0 G.T))}
    {Yf' : Set (Site (SequenceAverages.N0 G.T'))} (hZX : Yf ⊆ G.X) (hZZ : G.τ.map '' Yf = Yf')
    (C : Config N (SequenceAverages.N0 G.T)) (w : Site (SequenceAverages.N0 G.T) → Matˣ)
    (C' Ct : Config N (SequenceAverages.N0 G.T')) (w' wt : Site (SequenceAverages.N0 G.T') → Matˣ)
    (hg : ∀ μ x, x ∈ bondsOf Yf μ → (C'.gauge w') μ (G.τ.map x) = (C.gauge w) μ x)
    (hCt : ∀ μ x, x ∈ bondsOf Yf μ → Ct μ (G.τ.map x) = C μ x)
    (hwt : ∀ x ∈ Yf, wt (G.τ.map x) = w x)
    (hvc : ∀ z, (w' z)⁻¹ * wt z ∈ Gg.complexified) (μ : Fin 4) (y : Site (SequenceAverages.N0 G.T'))
    (hb : IsInteriorBond G.T' Yf' μ y) :
    current (PairConcrete.aC G.T') hG C' μ y =
      Ad ((w' y)⁻¹ * wt y) (current (PairConcrete.aC G.T') hG Ct μ y) := by
  have hagree : ∀ ν z, z ∈ bondsOf Yf' ν → C' ν z = (Ct.gauge fun y => (w' y)⁻¹ * wt y) ν z :=
    fun ν z hz => grid_v_config hZX hZZ C w C' Ct w' wt hg hCt hwt ν z hz
  rw [SupportCont.current_local (PairConcrete.aC G.T') hG _ _ μ y (six_of_interior hagree hb),
    CoreLean.current_gauge (PairConcrete.aC G.T') hG _ hvc]
  rfl

/-- **`v = e^{iμ}`, `‖μ‖ ⩽ 6t`** at the image of a site (see the module documentation). -/
theorem grid_v_exp {Gg : GaugeGroup N} (hG : Gg.LieInput) {w w' : Matˣ} {t : ℝ} (ht : t ≤ 1 / 128)
    (hw : ‖(w : Mat) - 1‖ ≤ t) (hw' : ‖(w' : Mat) - 1‖ ≤ t) (hl : (-Complex.I) • LogM (w : Mat) ∈ Gg.lieC)
    (hl' : (-Complex.I) • LogM (w' : Mat) ∈ Gg.lieC) :
    ∃ μ : Mat, μ ∈ Gg.lieC ∧ ‖μ‖ ≤ 6 * t ∧ w'⁻¹ * w = expU (Complex.I • μ) :=
  chart_v_exp hG ht hw hw' hl hl'

/-- **`‖v − id‖ ⩽ 3t`** at the image of a site. -/
theorem grid_v_bound {w w' : Matˣ} {t : ℝ} (ht : t ≤ 1 / 8) (hw : ‖(w : Mat) - 1‖ ≤ t)
    (hw' : ‖(w' : Mat) - 1‖ ≤ t) : ‖((w'⁻¹ * w : Matˣ) : Mat) - 1‖ ≤ 3 * t :=
  chart_v_bound ht hw hw'

end WGrid
end GridMaps
end CoreLean
