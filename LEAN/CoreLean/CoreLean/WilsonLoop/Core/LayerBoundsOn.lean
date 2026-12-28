module

public import CoreLean.WilsonLoop.Core.LayerPairSpace
public import CoreLean.WilsonLoop.Core.TwistForms

/-!
# The conditions of a pair on a part of a layer

The conditions of a pair of several scales on the layers (`IsLayerPairRep`; Core
`BALABAN_CORE.tex`, `def:evaluation-pairs`, (E1), (E3) and (E4)) are bounds at one bond, one
plaquette or one pair of sites at a time, counted at the first site.  This file has them on a set
`T` of first sites, with the unit of one scale `i`, so that a pair can have other bounds near some
sites of a layer than at the rest of it, as in Core `prop:lumped-rotations`.  The gauges on the
cubes, (E2), do not belong to a site and are left out.

* `LayerBounds.LeAt i b b'`: the bounds `b` of the index `i` are at most those of `b'`, except for
  the radii of the gauges on the cubes.
* `HasLayerBoundsOn C βd T i b q U A' F`: (E1), (E3), (E4) at the sites of `T`.
* `HasLayerBoundsOn.of_forall_mem`, `.mono_const`, `.mono_set`.
* `IsLayerPairRep.hasLayerBoundsOn`: the conditions on the layer `i` of a pair of several scales.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bounds `b` of the index `i` are at most those of `b'`**: of the plaquettes, of the second
entry and of the form; the radii of the gauges on the cubes are not compared. -/
structure LayerBounds.LeAt (i : ℕ) (b b' : LayerBounds) : Prop where
  /-- The bound of the plaquettes. -/
  plaq : b.plaq i ≤ b'.plaq i
  /-- The bound of the second entry. -/
  size : b.size i ≤ b'.size i
  /-- The bound of the form. -/
  form : b.form i ≤ b'.form i

theorem LayerBounds.LeAt.refl (i : ℕ) (b : LayerBounds) : b.LeAt i b := ⟨le_rfl, le_rfl, le_rfl⟩

/-- **The conditions (E1), (E3), (E4) of a pair at the sites of `T`**, in the unit of the scale `i`
and with the bounds `b` of the index `i` (Core `def:evaluation-pairs`; the conditions of
`IsLayerPairRep` on the layers, for `T` in the place of the layer `X_i`): for the plaquettes and
bonds of `X` which begin in `T` and the pairs of sites with the first site in `T`, with the real
part `U`, the form `A'` and the forms `F` of the second entry. -/
structure HasLayerBoundsOn (C : CubeSystem) {G : GaugeGroup N} (βd : ℝ) {X : Finset (Site C.size)}
    (T : Finset (Site C.size)) (i : ℕ) (b : LayerBounds) (q : PairOn N X) (U : SupportField G X)
    (A' : Form1 N C.size) (F : SecondEntryForms N C.size) : Prop where
  /-- (E1) The plaquettes of the real part. -/
  plaq_le : ∀ x ∈ T, ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    (plaqDev (U.extend 1) (x, μ, ν) : ℝ) ≤ b.plaq i * (C.spacing 0 / C.spacing i) ^ 2
  /-- (E1) The plaquettes of the pair. -/
  plaq_pair_le : ∀ x ∈ T, ∀ μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X →
    hs (((plaq q.toConfig μ ν x : GLN) : Mat) - 1) ≤ b.plaq i * (C.spacing 0 / C.spacing i) ^ 2
  /-- (E3) The form `A'` and its first differences. -/
  field : IsFieldOfSizeOn C.toScales (U.extend 1).toConfig X T i (b.form i) A'
  /-- (E4) The five numbers of the forms. -/
  size : F.IsOfSizeOn (U.extend 1).toConfig X T i βd (b.size i)

namespace HasLayerBoundsOn

variable {C : CubeSystem} {G : GaugeGroup N} {βd : ℝ} {X T T' : Finset (Site C.size)} {i : ℕ}
  {b b' : LayerBounds} {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size}
  {F : SecondEntryForms N C.size}

/-- The conditions weaken with the bounds. -/
theorem mono_const (h : HasLayerBoundsOn C βd T i b q U A' F) (hb : b.LeAt i b') :
    HasLayerBoundsOn C βd T i b' q U A' F :=
  ⟨fun x hx μ ν hμν hp ↦ (h.plaq_le x hx μ ν hμν hp).trans
      (mul_le_mul_of_nonneg_right hb.plaq (sq_nonneg _)),
    fun x hx μ ν hμν hp ↦ (h.plaq_pair_le x hx μ ν hμν hp).trans
      (mul_le_mul_of_nonneg_right hb.plaq (sq_nonneg _)),
    h.field.mono_const hb.form, h.size.mono_const hb.size⟩

/-- The conditions hold at the sites of a smaller set. -/
theorem mono_set (h : HasLayerBoundsOn C βd T i b q U A' F) (hT : T' ⊆ T) :
    HasLayerBoundsOn C βd T' i b q U A' F :=
  ⟨fun x hx ↦ h.plaq_le x (hT hx), fun x hx ↦ h.plaq_pair_le x (hT hx), h.field.mono_set hT,
    h.size.mono subset_rfl hT⟩

/-- **The conditions are local in the first site**: they hold on `T` if each site of `T` lies in a
set on which they hold. -/
theorem of_forall_mem (h : ∀ x ∈ T, ∃ T', x ∈ T' ∧ HasLayerBoundsOn C βd T' i b q U A' F) :
    HasLayerBoundsOn C βd T i b q U A' F :=
  ⟨fun x hx ↦ let ⟨_, hx', h'⟩ := h x hx; h'.plaq_le x hx',
    fun x hx ↦ let ⟨_, hx', h'⟩ := h x hx; h'.plaq_pair_le x hx',
    .of_forall_mem fun x hx ↦ let ⟨T', hx', h'⟩ := h x hx; ⟨T', hx', h'.field⟩,
    .of_forall_mem fun x hx ↦ let ⟨T', hx', h'⟩ := h x hx; ⟨T', hx', h'.size⟩⟩

end HasLayerBoundsOn

/-- The conditions of a pair of several scales on the layer `i`. -/
theorem IsLayerPairRep.hasLayerBoundsOn {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ}
    {Ω : ℕ → Finset (Site C.size)} {i j : ℕ} {X : Finset (Site C.size)} {bd : LayerBounds}
    {q : PairOn N X} {U : SupportField G X} {A' : Form1 N C.size} {F : SecondEntryForms N C.size}
    (h : IsLayerPairRep C G βd Br Ω j bd q U A' F) (hi : i ≤ j) :
    HasLayerBoundsOn C βd (layerOf Ω j X i) i bd q U A' F :=
  ⟨fun x hx μ ν hμν hp ↦ h.plaq_le i hi x μ ν hμν hp hx,
    fun x hx μ ν hμν hp ↦ h.plaq_pair_le i hi x μ ν hμν hp hx,
    ⟨h.form_le i hi, h.grad_le i hi⟩, h.size i hi⟩

end CoreLean.WilsonLoop
