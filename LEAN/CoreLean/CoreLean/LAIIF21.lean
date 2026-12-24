module

public import CoreLean.LAA2Holo
public import CoreLean.LAConsTermLocal
public import CoreLean.LACubeTQTransport
public import CoreLean.LAStepTerms
public import CoreLean.LAVpairSplit
public import CoreLean.LAConsGoodBg
public import CoreLean.LAConsZero
public import CoreLean.LACritDefs
public import CoreLean.LAIIF10

@[expose] public section

/-! # The transported critical data

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the critical pair, its real part and form, and
the transports of the first setting, carried to the second. The data of the second setting are the transports from `X̂`
(`GridMap.transport` with the defaults `1` for configurations and transformations, `0` for forms):
* `cfgT C` (`C(x)` at `τ(x)`, `1` elsewhere), `unitT w`, and `GridMap.transportF1` for forms;
* `cfgT (e^{ia₀F}U₀) = e^{ia₀τ_*F}(cfgT U₀)` on the whole torus (`cfgT_moveC`: at an image both sides are the values of
  the first setting, elsewhere both are `id`), the identity `hUY` of the comparison of the fourth terms;
* the transports `T_t = w_t⁻¹W'` with `w_t = unitT w_B` and the block chain transport `W'` of the second setting
  (`transT`): with `T' = w'⁻¹W'` of a chart of the second setting, `T' = vT_t` with `v = w'⁻¹w_t` at every site
  (`transT_rel`, the hypothesis `htr`), and `T_t(τx) = T(x)` where `W'(τx) = W(x)` (`transT_map`;
  `blockChainTransport_map`).
* `current_cfgT_mem`: the current of `cfgT C` has values in `𝔤^c` (`hJ`).
* `cfgT`, `unitT`, `cfgT_map`, `unitT_map`, `cfgT_moveC`, `current_cfgT_mem`, `transT`, `transT_rel`, `transT_map`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

/-- The transported configuration: `C(x)` at `τ(x)` for `x ∈ X̂`, `1` elsewhere. -/
def cfgT (C : Config N (SequenceAverages.N0 G.T)) : Config N (SequenceAverages.N0 G.T') :=
  fun μ => G.τ.transport G.X 1 (C (G.τ.σ.symm μ))

/-- The transported transformation: `w(x)` at `τ(x)` for `x ∈ X̂`, `1` elsewhere. -/
def unitT (w : Site (SequenceAverages.N0 G.T) → Matˣ) : Site (SequenceAverages.N0 G.T') → Matˣ :=
  G.τ.transport G.X 1 w

variable {G}

omit [NeZero N] in
lemma cfgT_map (C : Config N (SequenceAverages.N0 G.T)) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X)
    (μ : Fin 4) : G.cfgT C (G.τ.σ μ) (G.τ.map x) = C μ x := by
  show G.τ.transport G.X 1 (C (G.τ.σ.symm (G.τ.σ μ))) (G.τ.map x) = C μ x
  rw [Equiv.symm_apply_apply]
  exact G.τ.transport_map 1 (C μ) hx hx

omit [NeZero N] in
lemma unitT_map (w : Site (SequenceAverages.N0 G.T) → Matˣ) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    G.unitT w (G.τ.map x) = w x :=
  G.τ.transport_map 1 w hx hx

/-- **`cfgT (e^{ia₀F}U₀) = e^{ia₀τ_*F}(cfgT U₀)`** (see the module documentation). -/
theorem cfgT_moveC (U₀ : Config N (SequenceAverages.N0 G.T)) (F : Form1 N (SequenceAverages.N0 G.T)) :
    G.cfgT (AverageHolo.moveC U₀ (PairConcrete.aC G.T • F)) =
      AverageHolo.moveC (G.cfgT U₀) (PairConcrete.aC G.T' • G.τ.transportF1 G.X F) := by
  funext μ y
  by_cases h : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ
    show G.cfgT _ (G.τ.σ μ) (G.τ.map x) =
      expU (Complex.I • (PairConcrete.aC G.T' • G.τ.transportF1 G.X F) (G.τ.σ μ) (G.τ.map x)) *
        G.cfgT U₀ (G.τ.σ μ) (G.τ.map x)
    rw [cfgT_map _ hx.1, cfgT_map _ hx.1, Pi.smul_apply, Pi.smul_apply, transportF1_apply_map hx.1 hx.1, G.aC_eq]
    rfl
  · show G.τ.transport G.X 1 _ y = expU (Complex.I • (PairConcrete.aC G.T' • G.τ.transportF1 G.X F) μ y) *
      G.τ.transport G.X 1 (U₀ (G.τ.σ.symm μ)) y
    have e1 : G.τ.transport G.X 1 (AverageHolo.moveC U₀ (PairConcrete.aC G.T • F) (G.τ.σ.symm μ)) y = 1 := by
      unfold GridMap.transport; rw [dif_neg h]
    have e2 : G.τ.transport G.X 1 (U₀ (G.τ.σ.symm μ)) y = 1 := by
      unfold GridMap.transport; rw [dif_neg h]
    have e3 : G.τ.transportF1 G.X F μ y = 0 := by
      show G.τ.transport G.X 0 (F (G.τ.σ.symm μ)) y = 0
      unfold GridMap.transport; rw [dif_neg h]
    rw [e1, e2, Pi.smul_apply, Pi.smul_apply, e3, smul_zero, smul_zero, mul_one]
    exact (expU_zero).symm

/-- **The current of the transported configuration has values in `𝔤^c`** (the hypothesis `hJ`), when the configuration
of the first setting has values in `G^c` at the sites of `X̂`. -/
lemma current_cfgT_mem {Gg : GaugeGroup N} (hG : Gg.LieInput) (C : Config N (SequenceAverages.N0 G.T))
    (hC : ∀ μ x, x ∈ G.X → C μ x ∈ Gg.complexified) (μ : Fin 4) (y : Site (SequenceAverages.N0 G.T')) :
    current (PairConcrete.aC G.T') hG (G.cfgT C) μ y ∈ Gg.lieC := by
  refine current_mem (a := PairConcrete.aC G.T') hG (fun ν z => ?_) μ y
  show G.τ.transport G.X 1 (C (G.τ.σ.symm ν)) z ∈ Gg.complexified
  unfold GridMap.transport
  split_ifs with h
  · exact hC _ _ h.choose_spec.1.1
  · exact Gg.complexified.one_mem

/-- The transports `T_t = w_t⁻¹W'` of the second setting. -/
def transT (wt W' : Site (SequenceAverages.N0 G.T') → Matˣ) : Site (SequenceAverages.N0 G.T') → Matˣ :=
  fun y => (wt y)⁻¹ * W' y

omit [NeZero N] in
/-- **`T' = vT_t`, `v = w'⁻¹w_t`**, at every site. -/
lemma transT_rel (wt w' W' : Site (SequenceAverages.N0 G.T') → Matˣ) (y : Site (SequenceAverages.N0 G.T')) :
    (w' y)⁻¹ * W' y = ((w' y)⁻¹ * wt y) * transT wt W' y := by
  unfold transT
  group

omit [NeZero N] in
/-- **`T_t(τx) = T(x)`** where `w_t` and `W'` take the values of `w_B` and `W` at `τ(x)`. -/
lemma transT_map (w W : Site (SequenceAverages.N0 G.T) → Matˣ) (wt W' : Site (SequenceAverages.N0 G.T') → Matˣ)
    {x : Site (SequenceAverages.N0 G.T)} (hw : wt (G.τ.map x) = w x) (hW : W' (G.τ.map x) = W x) :
    transT wt W' (G.τ.map x) = (w x)⁻¹ * W x := by
  unfold transT
  rw [hw, hW]

end WGrid
end GridMaps
end CoreLean
