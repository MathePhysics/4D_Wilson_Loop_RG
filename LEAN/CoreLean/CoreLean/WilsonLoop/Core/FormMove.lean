module

public import CoreLean.AverageHolo
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm

/-!
# The move of a configuration by a form and a gauge transformation — `eq:moved-minimiser`

The complex configurations of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) are written
`U = (e^{ia₀H}V)^w`, with a form `H` with values in `𝔤^c` and a gauge transformation `w` with values
in the complexified group (`eq:moved-minimiser`, `prop:comparison`(ii),
`lem:wilson-configurations`).
`IsFormMove` is this identity on the bonds in a set.  The bounds of `H` and `w`, which differ from
one use to the next, are in the structures which extend it: `DomainSeq.IsMovedConfig`,
`IsComplexComparisonMove`, `DomainSeq.IsLayerMove`.

## References

* Core, `eq:moved-minimiser`, `prop:comparison`(ii), `lem:wilson-configurations`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo

variable {N n : ℕ} [NeZero n]

/-- **`U = (e^{iaH}V)^w` on `W`** (Core, `eq:moved-minimiser`): on the bonds in `W` the
configuration `U` is the move of `V` by the form `H` with values in `𝔤^c` and the gauge
transformation `w` with values in `G^c`; `a` is the spacing. -/
structure IsFormMove (G : GaugeGroup N) (W : Finset (Site n)) (a : ℝ) (V : Config N n)
    (H : Form1 N n) (w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (U : Config N n) : Prop where
  /-- `U = (e^{iaH}V)^w` on the bonds in `W`. -/
  eq_gauge_moveC : ∀ c ∈ bondsIn W, U c.1 c.2 = (moveC V ((a : ℂ) • H)).gauge w c.1 c.2
  /-- The form has values in `𝔤^c`. -/
  mem_lieC : ∀ μ x, H μ x ∈ G.lieC
  /-- The gauge transformation has values in `G^c`. -/
  gauge_mem_complexified : ∀ x, w x ∈ G.complexified

namespace IsFormMove

variable {G : GaugeGroup N} {W W' : Finset (Site n)} {a : ℝ} {V V' U U' : Config N n}
  {H : Form1 N n} {w : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- A move on `W` is one on a smaller set. -/
theorem mono (h : IsFormMove G W a V H w U) (hW : W' ⊆ W) : IsFormMove G W' a V H w U where
  __ := h
  eq_gauge_moveC c hc := h.eq_gauge_moveC c (bondsIn_mono hW hc)

/-- A move reads the two configurations on the bonds in `W`. -/
theorem congr (h : IsFormMove G W a V H w U) (hV : EqOnBondsIn W V V') (hU : EqOnBondsIn W U U') :
    IsFormMove G W a V' H w U' where
  __ := h
  eq_gauge_moveC c hc := by
    rw [← hU c hc, h.eq_gauge_moveC c hc, Config.gauge, Config.gauge, moveC, moveC, hV c hc]

/-- A move on the whole lattice is an identity of configurations. -/
theorem eq_of_univ (h : IsFormMove G Finset.univ a V H w U) :
    U = (moveC V ((a : ℂ) • H)).gauge w :=
  funext₂ fun μ x ↦ h.eq_gauge_moveC (μ, x) (mem_bondsIn.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

/-- The move of `V` by a form of `𝔤^c` and a gauge transformation of `G^c`. -/
theorem self (hH : ∀ μ x, H μ x ∈ G.lieC) (hw : ∀ x, w x ∈ G.complexified) :
    IsFormMove G W a V H w ((moveC V ((a : ℂ) • H)).gauge w) :=
  ⟨fun _ _ ↦ rfl, hH, hw⟩

end IsFormMove

end CoreLean.WilsonLoop
