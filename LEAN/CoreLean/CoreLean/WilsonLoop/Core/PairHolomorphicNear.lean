module

public import CoreLean.WilsonLoop.Core.EffectiveTerms

/-!
# Functions of the pairs holomorphic near a set

Core, the paragraph before `def:pair-families`: a function of the pairs on `X` is holomorphic near a
set `D` (`PairOn.HolomorphicNear`) if, on an open subset of the ambient space containing `D`, it
agrees at the pairs with values in `G^c` and `𝔤^c` with holomorphic functions of the coordinates.
This is clause (i) of `def:regular-terms` (`RegularFamily.IsRegular.holomorphicNear`). The algebra
of such functions:

* `PairOn.HolomorphicNear.mono`: near a set, near every smaller set;
* `PairOn.HolomorphicNear.add`, `PairOn.HolomorphicNear.const_mul`, `PairOn.holomorphicNear_const`;
* `PairOn.HolomorphicOn.holomorphicNear`: a function holomorphic on the set of all pairs
  (`PairOn.HolomorphicOn G univ`) is holomorphic near every set, since its extension is the
  function itself.
-/

@[expose] public section

open Set Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.PairOn

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)} {D D' : Set (PairOn N X)}
  {f g : PairOn N X → ℂ}

/-- Holomorphy near a set implies it near every smaller set. -/
theorem HolomorphicNear.mono (hf : HolomorphicNear G D f) (h : D' ⊆ D) : HolomorphicNear G D' f :=
  let ⟨O, hO, hD, hf⟩ := hf
  ⟨O, hO, (image_mono h).trans hD, hf⟩

/-- A constant function is holomorphic near every set. -/
theorem holomorphicNear_const (a : ℂ) : HolomorphicNear G D fun _ ↦ a :=
  ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ ↦
    ⟨univ, univ_mem, fun _ ↦ a, differentiableOn_const _, fun _ _ _ _ ↦ rfl⟩⟩

/-- The sum of two functions holomorphic near a set is holomorphic near it. -/
theorem HolomorphicNear.add (hf : HolomorphicNear G D f) (hg : HolomorphicNear G D g) :
    HolomorphicNear G D (f + g) := by
  obtain ⟨O, hO, hDO, hf⟩ := hf
  obtain ⟨O', hO', hDO', hg⟩ := hg
  refine ⟨O ∩ O', hO.inter hO', subset_inter hDO hDO', fun q hq hqO ↦ ?_⟩
  obtain ⟨V, hV, H, hH, he⟩ := hf q hq hqO.1
  obtain ⟨V', hV', H', hH', he'⟩ := hg q hq hqO.2
  exact ⟨V ∩ V', inter_mem hV hV', H + H', (hH.mono inter_subset_left).add
    (hH'.mono inter_subset_right), fun p hp hpV hpO ↦ by
      simp only [Pi.add_apply, he p hp hpV.1 hpO.1, he' p hp hpV.2 hpO.2]⟩

/-- A constant multiple of a function holomorphic near a set is holomorphic near it. -/
theorem HolomorphicNear.const_mul (hf : HolomorphicNear G D f) (a : ℂ) :
    HolomorphicNear G D fun q ↦ a * f q := by
  obtain ⟨O, hO, hDO, hf⟩ := hf
  refine ⟨O, hO, hDO, fun q hq hqO ↦ ?_⟩
  obtain ⟨V, hV, H, hH, he⟩ := hf q hq hqO
  exact ⟨V, hV, fun x ↦ a * H x, hH.const_mul a, fun p hp hpV hpO ↦
    congrArg (a * ·) (he p hp hpV hpO)⟩

/-- **A function holomorphic on the set of all pairs is holomorphic near every set**: the
extension in `PairOn.HolomorphicOn G univ f` agrees with `f` at every pair. -/
theorem HolomorphicOn.holomorphicNear (hf : HolomorphicOn G univ f) : HolomorphicNear G D f := by
  obtain ⟨O, hO, hDO, g, hgf, h⟩ := hf
  refine ⟨O, hO, (image_mono (subset_univ D)).trans hDO, fun q hq hqO ↦ ?_⟩
  obtain ⟨V, hV, H, hH, he⟩ := h q hq hqO
  exact ⟨V, hV, H, hH, fun p hp hpV hpO ↦ (hgf (mem_univ p)).symm.trans (he p hp hpV hpO)⟩

end CoreLean.WilsonLoop.PairOn
