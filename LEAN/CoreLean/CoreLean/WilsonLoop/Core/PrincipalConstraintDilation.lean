module

public import CoreLean.RetainedBackgroundFieldStatement
public import CoreLean.RetainedInteriorStraddling
public import CoreLean.SFConstraintBound
public import CoreLean.WilsonLoop.Core.SeqDomDilation

/-!
# The constraint of the data under a dilation — `𝔟` is of degree `-1`

The constraint `𝔟(V, V₀)` of data `V` relative to data `V₀` on the bonds of the layers of a
sequence (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:constraint-field`, with the
principal logarithm; upstream's `principalConstraintField`) is
`𝔟(c) = (i a_c)⁻¹ Log(m(c₋)⁻¹ V(c) m(c₊) V₀(c)⁻¹)`, where the factors `m` at the ends of `c` are
group means of the transports of the data of the layer below over the blocks of the ends.  If
`S'` is the sequence `S` in other units (`CoreLean.Lattices.SeqDom.IsDilation`, every length
multiplied by `λ`), the data of `S` are data of `S'` along the transport of the bonds of the
layers (`IsDilation.lbondEquiv`); the quotient inside the logarithm reads the lattices only, and
the spacing `a_c` is multiplied by `λ`, so the constraint is of degree `-1`:
`𝔟'(V ∘ λ⁻¹, V₀ ∘ λ⁻¹)(λc) = λ⁻¹ 𝔟(V, V₀)(c)`.  This is the dilation counterpart of
`Core/PrincipalConstraintTranslation.lean`.

## Main statements

* `CoreLean.MultiscaleAverages.up_cast`: the parent site `Ly` commutes with the transport along
  equalities of sizes.
* `CoreLean.RetainedGauge.blockTransport_cast`: the transports of a block commute with it.
* `CoreLean.Lattices.SeqDom.IsDilation.dilation_levelPoint`, `dilation_bend`: the dilation maps
  the point of a site of `T^{(j)}` to the point of the transported site, and the upper end of a
  bond to the upper end of the dilated bond.
* `IsDilation.layerConfig_comp_symm`: the data of a layer, read as a configuration of its level,
  are transported.
* `IsDilation.principalConstraintFactor_comp_symm`: the factors at the ends.
* `IsDilation.principalConstraintField_comp_symm`: the constraint
  `𝔟'(V ∘ λ⁻¹, V₀ ∘ λ⁻¹)(λc) = λ⁻¹ 𝔟(V, V₀)(c)`.
* `IsDilation.retainedBackgroundConstraint_comp_symm`: the constraint `𝔟_Y` of the moved data
  `e^{iY}V₀` of upstream's background-field theorem; the rows `Y` are not rescaled.

## References

* Core, `def:constraint-field`, `thm:background-field`.
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The parent sites and the transports of a block along an equality of sizes -/

/-- **The parent site `Ly` of `T^{(j)}` of a site `y` of `T^{(j+1)}` commutes with the transport
along equalities of sizes**, for two equal blocking factors `L = 2h + 1 = 2h' + 1`. -/
theorem MultiscaleAverages.up_cast {h m k h' m' k' j : ℕ} (hh : h = h')
    (e₀ : nn h m k j = nn h' m' k' j) (e₁ : nn h m k (j + 1) = nn h' m' k' (j + 1))
    (y : Site (nn h m k (j + 1))) :
    up h' m' k' j (y.cast e₁) = (up h m k j y).cast e₀ := by
  subst hh
  have key : ∀ {n₀ n₀' n₁ n₁' : ℕ} (e₀ : n₀ = n₀') (e₁ : n₁ = n₁') (y : Site n₁),
      (fun ν ↦ (((2 * h + 1) * ((y.cast e₁) ν).val : ℕ) : ZMod n₀')) =
        Site.cast e₀ (fun ν ↦ (((2 * h + 1) * (y ν).val : ℕ) : ZMod n₀)) := by
    intro n₀ n₀' n₁ n₁' e₀ e₁ y
    subst e₀ e₁
    rfl
  exact key e₀ e₁ y

/-- **The transports of a block commute with the transport along an equality of sizes.** -/
theorem RetainedGauge.blockTransport_cast (t : TransportRule) {n n' : ℕ} [NeZero n] [NeZero n']
    (e : n = n') (V : Config N n) (y : Site n) (h : ℕ) (x : BlockPaths.Pts h) :
    blockTransport t (V.cast e) (y.cast e) h x = blockTransport t V y h x := by
  subst e
  rfl

namespace Lattices.SeqDom.IsDilation

variable {S S' : SeqDom} (h : S.IsDilation S')
include h

/-! ### The points of the levels and the ends of the bonds -/

/-- **The dilation of the point of a site of `T^{(j)}` is the point of the transported site**,
`j ≤ k, k'` (Core `def:lattices`(ii): `T^{(j)} = (a_j ℤ / ℓ_𝕋 ℤ)^4`, with `a_j` and `ℓ_𝕋` multiplied
by `λ`). -/
theorem dilation_levelPoint {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    (x : Site (nn (hS S) S.mT S.k j)) :
    S.dilation S' (levelPoint S j x) = levelPoint S' j (x.cast (h.nn_eq hj hj')) := by
  have hy := RetainedGauge.levelPoint_mem_lattice S hj x
  rw [← RetainedGauge.levelPoint_crd S' hj' (h.dilation_mem_TL_iff.2 hy),
    h.crd_dilation hj hj' (S.TL_subset_TL_zero j hy),
    RetainedInteriorStraddling.levelCoordinates S hj]

/-- **The dilation maps the upper end of a bond to the upper end of the dilated bond** (Core
`def:bonds`(i): `b_+ = b_- + a_j e_μ`, with `a_j` multiplied by `λ`). -/
theorem dilation_bend (j : ℕ) (y : Tor (ellT S.L S.mT)) (μ : Fin 4) :
    S.dilation S' (S.bend j y μ) = S'.bend j (S.dilation S' y) μ := by
  rw [SFBounds.bend_eq_step, SFBounds.bend_eq_step, map_add, h.dilation_step]

/-! ### The data of a layer and the factors at the ends -/

/-- **The data of a layer, read as a configuration of its level, are transported**: for the data
`V ∘ λ⁻¹` of `S'` the configuration of the level `j ≤ k, k'` (`layerConfig`) is the transport of
that of `V` (the restrictions of `V` to the bonds of `Γ_{j-1}` read by the factors `m_j` of Core
`def:constraint-field`(ii)). -/
theorem layerConfig_comp_symm (V : LBond S → GLN) {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k) :
    layerConfig S' (V ∘ h.lbondEquiv.symm) j = (layerConfig S V j).cast (h.nn_eq hj hj') := by
  classical
  funext μ x'
  obtain ⟨x, rfl⟩ := Site.cast_surjective (h.nn_eq hj hj') x'
  rw [Config.cast_apply_cast]
  have hb : SequenceIndex.IsLayerBond S' (j, levelPoint S' j (x.cast (h.nn_eq hj hj')), μ) ↔
      SequenceIndex.IsLayerBond S (j, levelPoint S j x, μ) := by
    rw [← h.dilation_levelPoint hj hj', h.isLayerBond_iff]
  unfold layerConfig
  dsimp only
  split_ifs with h1 h2 h2
  · change V (h.lbondEquiv.symm (⟨_, h1⟩ : LBond S')) = V (⟨_, h2⟩ : LBond S)
    congr 1
    refine (Equiv.symm_apply_eq h.lbondEquiv).2 (Subtype.ext ?_)
    change (j, _, μ) = (j, S.dilation S' (levelPoint S j x), μ)
    rw [h.dilation_levelPoint hj hj']
  · exact absurd (hb.1 h1) h2
  · exact absurd (hb.2 h2) h1
  · rfl

/-- **The factors of the constraint at the ends are transported**: at the level `n + 1 ≤ k, k'`,
the factor of the data `V ∘ λ⁻¹` relative to `V₀ ∘ λ⁻¹` of `S'` at the point of the transported
site is that of `V` relative to `V₀` at the point of the site (`layerConfig_comp_symm`,
`blockTransport_cast`). -/
theorem principalConstraintFactor_comp_symm [NeZero N] (V₀ V : LBond S → GLN) {n : ℕ}
    (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k) (x : Site (nn (hS S) S.mT S.k (n + 1))) :
    principalConstraintFactor S' (V₀ ∘ h.lbondEquiv.symm) (V ∘ h.lbondEquiv.symm) (n + 1)
        (levelPoint S' (n + 1) (x.cast (h.nn_eq hn hn'))) =
      principalConstraintFactor S V₀ V (n + 1) (levelPoint S (n + 1) x) := by
  classical
  have hΩ : levelPoint S' (n + 1) (x.cast (h.nn_eq hn hn')) ∈ S'.Ω (n + 1) ↔
      levelPoint S (n + 1) x ∈ S.Ω (n + 1) := by
    rw [← h.dilation_levelPoint hn hn', h.dilation_mem_Ω_iff]
  have e₀ := h.nn_eq (j := n) (by omega) (by omega)
  have hup : up (hS S') S'.mT S'.k n (crd S' (n + 1) (levelPoint S' (n + 1)
      (x.cast (h.nn_eq hn hn')))) = (up (hS S) S.mT S.k n x).cast e₀ := by
    rw [RetainedInteriorStraddling.levelCoordinates S' hn']
    exact up_cast h.hS_eq.symm e₀ _ x
  simp only [principalConstraintFactor, hΩ, hup, RetainedInteriorStraddling.levelCoordinates S hn,
    h.layerConfig_comp_symm _ (j := n) (by omega) (by omega)]
  split_ifs
  · rfl
  · have key : ∀ {hp hp' : ℕ} (hh : hp = hp') {L L' : ℕ} (hL : L = L') {n₀ n₀' : ℕ} [NeZero n₀]
        [NeZero n₀'] (e : n₀ = n₀') (W W₀ : Config N n₀) (z : Site n₀),
        expU (((L' : ℂ) ^ 4)⁻¹ • ∑ x : BlockPaths.Pts hp', Logarithm.principalLog
            ((blockTransport .mean (W.cast e) (z.cast e) hp' x *
              (blockTransport .mean (W₀.cast e) (z.cast e) hp' x)⁻¹ : GLN) : Mat)) =
          expU (((L : ℂ) ^ 4)⁻¹ • ∑ x : BlockPaths.Pts hp, Logarithm.principalLog
            ((blockTransport .mean W z hp x *
              (blockTransport .mean W₀ z hp x)⁻¹ : GLN) : Mat)) := by
      intro hp hp' hh L L' hL n₀ n₀' _ _ e W W₀ z
      subst hh hL e
      rfl
    exact key h.hS_eq.symm h.L_eq.symm e₀ _ _ _

/-- **The constraint is of degree `-1` under a dilation** (Core `def:constraint-field`, with the
principal logarithm): `𝔟'(V ∘ λ⁻¹, V₀ ∘ λ⁻¹)(λc) = λ⁻¹ 𝔟(V, V₀)(c)` at every bond `c` of the
layers; the quotient inside the logarithm is the same, and `a_{λc} = λ a_c`. -/
theorem principalConstraintField_comp_symm [NeZero N] (V V₀ : LBond S → GLN) (c : LBond S) :
    principalConstraintField S' (V ∘ h.lbondEquiv.symm) (V₀ ∘ h.lbondEquiv.symm)
        (h.lbondEquiv c) =
      ((S.dilationFactor S' : ℂ))⁻¹ • principalConstraintField S V V₀ c := by
  have hjk : c.1.1 ≤ S.k := c.2.1
  have hjk' : c.1.1 ≤ S'.k := (h.lbondEquiv c).2.1
  have hy0 : c.1.2.1 = levelPoint S c.1.1 (crd S c.1.1 c.1.2.1) :=
    (RetainedGauge.levelPoint_crd S hjk c.2.2.1).symm
  -- the ends of the image of `c` are the points of the transported sites
  have hlow : (h.lbondEquiv c).1.2.1 =
      levelPoint S' c.1.1 ((crd S c.1.1 c.1.2.1).cast (h.nn_eq hjk hjk')) := by
    rw [lbondEquiv_val, ← h.dilation_levelPoint hjk hjk', ← hy0]
  have hup : S.bend c.1.1 c.1.2.1 c.1.2.2 =
      levelPoint S c.1.1 (crd S c.1.1 c.1.2.1 + unit _ c.1.2.2) := by
    rw [SFBounds.bend_eq_step, RetainedInteriorStraddling.levelPoint_step S hjk, ← hy0]
  have hupT : S'.bend c.1.1 (h.lbondEquiv c).1.2.1 (h.lbondEquiv c).1.2.2 =
      levelPoint S' c.1.1 ((crd S c.1.1 c.1.2.1 + unit _ c.1.2.2).cast (h.nn_eq hjk hjk')) := by
    rw [lbondEquiv_val, ← h.dilation_bend, hup, h.dilation_levelPoint hjk hjk']
  -- the factors at the ends
  have hfac : ∀ x : Site (nn (hS S) S.mT S.k c.1.1),
      principalConstraintFactor S' (V₀ ∘ h.lbondEquiv.symm) (V ∘ h.lbondEquiv.symm) c.1.1
          (levelPoint S' c.1.1 (x.cast (h.nn_eq hjk hjk'))) =
        principalConstraintFactor S V₀ V c.1.1 (levelPoint S c.1.1 x) := by
    obtain ⟨⟨j, y, μ⟩, hc⟩ := c
    cases j with
    | zero => intro x; rfl
    | succ n => exact h.principalConstraintFactor_comp_symm V₀ V hjk hjk'
  simp only [principalConstraintField, constraintQuotientWithFactor, Function.comp_apply,
    Equiv.symm_apply_apply]
  change (Complex.I * ((h.lbondEquiv c).ac : ℂ))⁻¹ • _ = _ • (Complex.I * (c.ac : ℂ))⁻¹ • _
  rw [show (h.lbondEquiv c).scale = c.1.1 from rfl, show c.scale = c.1.1 from rfl, hupT, hlow,
    hfac, hfac, hup, ← hy0, ac_lbondEquiv, smul_smul, Complex.ofReal_mul]
  congr 1
  rw [mul_left_comm, mul_inv]

/-- **The constraint `𝔟_Y` of the moved data is of degree `-1` under a dilation** (Core
`thm:background-field`, `def:constraint-field`): for the rows `Y ∘ λ⁻¹` and the data `V₀ ∘ λ⁻¹`
of `S'`, the constraint at `λc` is `λ⁻¹` times that of `Y` and `V₀` at `c`.  The rows are not
rescaled: the moved data `e^{iY}V₀` are transported as they are. -/
theorem retainedBackgroundConstraint_comp_symm [NeZero N] (V₀ : LBond S → GLN)
    (Y : LBond S → Mat) (c : LBond S) :
    RetainedVariational.retainedBackgroundConstraint (V₀ ∘ h.lbondEquiv.symm)
        (Y ∘ h.lbondEquiv.symm) (h.lbondEquiv c) =
      ((S.dilationFactor S' : ℂ))⁻¹ • RetainedVariational.retainedBackgroundConstraint V₀ Y c :=
  h.principalConstraintField_comp_symm (RetainedVariational.retainedBackgroundMovedData V₀ Y) V₀ c

end Lattices.SeqDom.IsDilation

end CoreLean
