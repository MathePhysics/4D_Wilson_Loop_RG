module

public import CoreLean.RetainedCloseTransports
public import CoreLean.RetainedDataExtension
public import CoreLean.WilsonLoop.Core.AxialSmallness
public import CoreLean.WilsonLoop.GaugeGroup.ExpUnitary
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The transports of close fields — `lem:close-transports`, for the transport rules

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:close-transports`; also
`lem:moved-transports`(ii), (iii)) compares the transports in a block `B^1(y)` of two gauge fields
`V₀` and `V` which are close on the bonds of the block: if the plaquettes of `V₀` in the block are
small and `‖V(b) V₀(b)⁻¹ - 1‖ ≤ α` with a small `α`, then
`‖V_𝔱(y, x) V_{0,𝔱}(y, x)⁻¹ - 1‖ ≤ 48 π L α`.  Upstream proves the lemma for the mean transports of
two configurations (`CoreLean.RetainedCloseTransports.retained_close_transports`).  This file states
it as a property of a transport rule, at the blocks of order one of a scale, and proves it for the
Core's two rules `ax` and `m`.

A rule `CoreLean.WilsonLoop.TransportRule` need not have the property: the structure asks no
continuity in the field.  The statements which compare the transports of two fields for an abstract
rule take it as a hypothesis on the rule: for `lem:old-tests`(i) this is
`MinimiserConstants.IsMinimalOrbit.eventually_transportsHold_of_hasCloseTransports`.

## Main definitions

* `CoreLean.WilsonLoop.TransportRule.HasCloseTransports`: the bound of `lem:close-transports` for a
  rule, at the threshold `c` of the plaquettes and of `α`.

## Main statements

* `CoreLean.WilsonLoop.TransportRule.HasCloseTransports.norm_transport_sub_one_le`: the transports
  of a field near `1` in a block are near `1`.
* `CoreLean.WilsonLoop.TransportRule.hasCloseTransports_ax`: the axial rule has it at every
  threshold.
* `CoreLean.WilsonLoop.TransportRule.exists_hasCloseTransports_mean`: the mean rule has it at a
  threshold which depends on `G`, `r_G` and `L` only.
* `CoreLean.WilsonLoop.TransportRule.exists_hasCloseTransports`: **`lem:close-transports`** for
  the Core's two rules, `TransportRule.ofRetained t`, at one threshold.
* `CoreLean.WilsonLoop.Scales.meanDomain_of_close`: two fields which are close on a block, one of
  them with small plaquettes there, lie in the domain of the mean.

## Implementation notes

* **The bound, not the exponent.**  The Core's lemma writes the ratio of the two transports as
  `e^{iZ}` with `Z ∈ 𝔤`, `‖Z‖ ≤ 48 π L α`; `HasCloseTransports` keeps the bound of the ratio.  A
  user of `Z`, such as `lem:landau-constraint`, takes it from upstream's theorem.
* **The property does not determine the rule.**  It bounds the ratio of the transports of two
  fields and reads no transport of one field: a rule with the factors of a function with values in
  the centre of `G` at the points off the centres has it with the rule itself.  A statement on the
  Core's rules is one on `TransportRule.ofRetained t`.
* **Home.**  `Scales.meanDomain_of_close` belongs next to `Scales.meanDomain_of_plaqBoundHS`
  (`Core/MeanTransport.lean`); it is here because that file has many dependents.

## References

* Core, `lem:close-transports`, `lem:moved-transports`(ii), (iii), `def:transports`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RegularAverages RelativeAverage
  RetainedCloseTransports

variable {G : GaugeGroup N} {S : Scales}

/-- **Two close fields lie in the domain of the mean** (Core, the proof of `lem:close-transports`):
let `V₀` and `V` be gauge fields of `T^{(n)}` with `|V₀(∂p) - 1| ≤ β` for the plaquettes with
corners in the block of order one of `z`, and `‖V(b) V₀(b)⁻¹ - 1‖ ≤ α` for the bonds of the block,
of both orientations.  The ratio of the holonomies of `V` along two paths of the block is within
`6 h² √N β + 8 h α` of `1`, `h = (L - 1)/2` (upstream's `RetainedCloseTransports.pair_ratio_bound`),
so that `V` lies in the domain of the mean at `z` of every radius `ρ ≤ 1/2` which is at least this
number. -/
theorem Scales.meanDomain_of_close {n : ℕ} (hn : n + 1 ≤ S.k) {V₀ V : GField G (S.cellNum n)}
    {z : Site (S.cellNum n)} {α β ρ : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hP : PlaqBoundHS V₀.toConfig (block (S.blockCentre n hn z) ((S.L - 1) / 2)) β)
    (hV : ∀ b : Bond (S.cellNum n), b.site ∈ block (S.blockCentre n hn z) ((S.L - 1) / 2) →
      b.plus ∈ block (S.blockCentre n hn z) ((S.L - 1) / 2) →
        ‖((V.toConfig.val b * (V₀.toConfig.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α)
    (hρ : 6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (Real.sqrt N * β) +
      8 * (((S.L - 1) / 2 : ℕ) : ℝ) * α ≤ ρ) (hρ₂ : ρ ≤ 1 / 2) :
    S.MeanDomain hn ρ V.toConfig z :=
  meanDomainAt_of_norm_quotG_sub_one_le hρ₂ fun i ↦
    (pair_ratio_bound V₀.toConfig V.toConfig V₀.isGaugeField_toConfig V.isGaugeField_toConfig
      (S.blockCentre n hn z) ((S.L - 1) / 2) (S.blockPt hn z) (by positivity)
      (fun μ ν x _ hx ↦ (opNorm_le_sqrt_mul_hs _).trans
        (mul_le_mul_of_nonneg_left (hP μ ν x hx) (Real.sqrt_nonneg _))) hα hV _ _
      (ordG_perm _ _ _) (ordG_perm _ _ _)).trans hρ

namespace TransportRule

/-- **The transports of close fields** (Core, `lem:close-transports`), as a property of a transport
rule `𝔱`, at the threshold `c`: for two gauge fields `V₀`, `V` of `T^{(n)}` and the block of order
one of a point `z`, with centre `y`, if `|V₀(∂p) - 1| ≤ c` for the plaquettes with corners in the
block, and `‖V(b) V₀(b)⁻¹ - 1‖ ≤ α ≤ c` for the bonds of the block, then
`‖V_𝔱(y, z) V_{0,𝔱}(y, z)⁻¹ - 1‖ ≤ 48 π L α`.  The Core's rules `ax` and `m` have it
(`exists_hasCloseTransports`).  It keeps the bound of the Core's exponent `Z`, not `Z ∈ 𝔤`, and it
does not determine the rule. -/
structure HasCloseTransports (𝔱 : TransportRule G S) (c : ℝ) : Prop where
  /-- `‖V_𝔱(y, z) V_{0,𝔱}(y, z)⁻¹ - 1‖ ≤ 48 π L α` for fields which are close on the block. -/
  norm_transport_mul_inv_sub_one_le : ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {V₀ V : GField G (S.cellNum n)}
    {z : Site (S.cellNum n)} {α : ℝ},
    (∀ x μ ν, (∀ w ∈ plaqCorners x μ ν,
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
          CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) →
      (plaqDev V₀ (x, μ, ν) : ℝ) ≤ c) →
    (∀ μ x, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      ‖(((V μ x * (V₀ μ x)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α) →
    α ≤ c →
    ‖(((𝔱.transport n hn V z * (𝔱.transport n hn V₀ z)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
      48 * Real.pi * S.L * α

/-- The property at a smaller threshold. -/
theorem HasCloseTransports.mono {𝔱 : TransportRule G S} {c c' : ℝ} (h : 𝔱.HasCloseTransports c)
    (hc : c' ≤ c) : 𝔱.HasCloseTransports c' :=
  ⟨fun hn _ _ _ _ hP hV hα ↦ h.norm_transport_mul_inv_sub_one_le hn
    (fun x μ ν hx ↦ (hP x μ ν hx).trans hc) hV (hα.trans hc)⟩

/-- **The transports of a field near `1`** (Core, `lem:close-transports`, for `V₀ = 1`): for a rule
with close transports at the threshold `c`, which transports the trivial field trivially, if
`‖V(b) - 1‖ ≤ α ≤ c` on the bonds of the block of order one of `z`, then the transport to `z` is
within `48 π L α` of `1`. -/
theorem HasCloseTransports.norm_transport_sub_one_le {𝔱 : TransportRule G S} {c : ℝ}
    (h : 𝔱.HasCloseTransports c) (h₁ : 𝔱.TransportsOne) (hc : 0 ≤ c) {n : ℕ}
    (hn : n + 1 ≤ S.k) {V : GField G (S.cellNum n)} {z : Site (S.cellNum n)} {α : ℝ}
    (hV : ∀ μ x, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      ‖((V μ x : GLN) : Mat) - 1‖ ≤ α) (hα : α ≤ c) :
    ‖((𝔱.transport n hn V z : GLN) : Mat) - 1‖ ≤ 48 * Real.pi * S.L * α := by
  have key := h.norm_transport_mul_inv_sub_one_le hn (V₀ := 1) (V := V) (z := z)
    (fun x μ ν _ ↦ by simpa using hc) (fun μ x hx hx' ↦ by simpa using hV μ x hx hx') hα
  rwa [h₁, _root_.inv_one, mul_one] at key

/-- A block of order one contains a bond, so that a bound of the bonds of a block is not
negative. -/
private theorem nonneg_of_forall_bond {n : ℕ} (hn : n + 1 ≤ S.k) {z : Site (S.cellNum n)} {α : ℝ}
    {f : Fin 4 → Site (S.cellNum n) → ℝ} (hf : ∀ μ x, 0 ≤ f μ x)
    (h : ∀ μ x, CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z → f μ x ≤ α) : 0 ≤ α := by
  have hL := S.three_le_L
  have h₀ := S.parent_ofs_blockCentre hn (z := z) (m := 0) (by simp)
  have h₁ := S.parent_ofs_blockCentre hn (z := z) (m := Pi.single 0 1) fun μ ↦ by
    rcases eq_or_ne μ 0 with rfl | hμ
    · rw [Pi.single_eq_same]
      omega
    · simp [hμ]
  have he : ofs (S.blockCentre n hn z) 0 + unit _ 0 =
      ofs (S.blockCentre n hn z) (Pi.single 0 1) := by
    rw [← ofs1, zero_add]
  exact (hf _ _).trans (h 0 _ h₀ ((congrArg _ he).trans h₁))

/-- **The axial transports of close fields** (Core, `lem:moved-transports`(ii), the rule `ax`): the
axial path of a point of a block has at most `4 (L - 1)/2` bonds, all in the block, and on each the
ratio of the fields, a unitary matrix, lies within `α` of `1` (upstream's
`LatticePaths.hol_ratio`).  No smallness is needed, so that the threshold is arbitrary. -/
theorem hasCloseTransports_ax (c : ℝ) : (ax G S).HasCloseTransports c := by
  refine ⟨fun {n} hn {V₀ V z α} _ hV _ ↦ ?_⟩
  have hα : 0 ≤ α := nonneg_of_forall_bond hn (fun _ _ ↦ norm_nonneg _) hV
  have hlen : ((S.axialBlockPath hn z).length : ℝ) ≤ 2 * S.L := by
    have h : (S.axialBlockPath hn z).length ≤ 4 * ((S.L - 1) / 2) :=
      length_stair_le _ (S.inM_axialOffset hn z) (List.Perm.refl _)
    exact_mod_cast h.trans (by omega)
  have h := hol_ratio V.isGaugeField_toConfig V₀.isGaugeField_toConfig (S.axialBlockPath hn z)
    fun b hb ↦ RetainedVariational.dataExtension_oriented_ratio _ _ V.isGaugeField_toConfig
      V₀.isGaugeField_toConfig {x | CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z} hV b
      (S.parent_site_of_mem_axialBlockPath hn hb) (S.parent_plus_of_mem_axialBlockPath hn hb)
  refine h.trans (mul_le_mul_of_nonneg_right (hlen.trans ?_) hα)
  nlinarith [Real.pi_gt_three, (Nat.cast_nonneg S.L : (0 : ℝ) ≤ S.L)]

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ}

/-- **The mean transports of close fields** (Core, `lem:close-transports`): the rule `m` has the
bound at a threshold `c > 0` which depends on `G`, `r_G = r` and `L` only.  The bound is upstream's
`RetainedCloseTransports.retained_close_transports`; the smallness of the plaquettes and of `α`
puts both fields in the domain of the mean, where the rule `TransportRule.mean` is the mean
transport (`RetainedCloseTransports.pair_ratio_bound`, `mean_transport_of_meanDomain`). -/
theorem exists_hasCloseTransports_mean (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Scales, S.L = L → (mean S hr hG).HasCloseTransports c := by
  obtain ⟨ρ, hρ, hclose⟩ := retained_close_transports G G.isClosed_mats
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hϱ := GaugeGroup.meanRadiusOf_pos hr.pos
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  set c := min (min (ρ / (200 * Real.sqrt N * L ^ 2)) (ρ / (24 * Real.pi * L)))
    (GaugeGroup.meanRadiusOf r / (6 * L ^ 2 * Real.sqrt N + 8 * L)) with hc
  have hc₀ : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  refine ⟨c, hc₀, fun S hSL ↦ ⟨fun {n} hn {V₀ V z α} hP hV hαc ↦ ?_⟩⟩
  have hα : 0 ≤ α := nonneg_of_forall_bond hn (fun _ _ ↦ norm_nonneg _) hV
  set y := S.blockCentre n hn z with hy
  set h := (S.L - 1) / 2 with hh
  have hLh : 2 * h + 1 = L := by
    have := S.odd_L
    rw [hSL] at this hh
    obtain ⟨m, rfl⟩ := this
    omega
  have hhL : (h : ℝ) ≤ L := by exact_mod_cast (by omega : h ≤ L)
  have hblock : ∀ {w}, w ∈ block y h →
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) w =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z :=
    fun hw ↦ S.parent_eq_of_mem_regB_blockCentre hn hw
  have hPHS : PlaqBoundHS V₀.toConfig (block y h) c := by
    rw [block_eq_regB]
    exact S.plaqBoundHS_regB_blockCentre_of_parent_eq hn hP
  have hval : ∀ {W : GField G (S.cellNum n)}, (∀ μ x,
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z →
      ‖(((W μ x * (V₀ μ x)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α) → ∀ b : Bond (S.cellNum n),
      b.site ∈ block y h → b.plus ∈ block y h →
        ‖((W.toConfig.val b * (V₀.toConfig.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α := fun hW b hb hb' ↦
    RetainedVariational.dataExtension_oriented_ratio _ _ (GField.isGaugeField_toConfig _)
      V₀.isGaugeField_toConfig {x | CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x =
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z} hW b (hblock hb) (hblock hb')
  -- both fields lie in the domain of the mean
  have hdom : ∀ {W : GField G (S.cellNum n)}, (∀ b : Bond (S.cellNum n),
      b.site ∈ block y h → b.plus ∈ block y h →
        ‖((W.toConfig.val b * (V₀.toConfig.val b)⁻¹ : GLN) : Mat) - 1‖ ≤ α) →
      S.MeanDomain hn (GaugeGroup.meanRadiusOf r) W.toConfig z := by
    intro W hW
    refine S.meanDomain_of_close hn hc₀.le hα hPHS hW ?_
      ((GaugeGroup.meanRadiusOf_le_inv_1024 r).trans (by norm_num))
    have hc' : c * (6 * L ^ 2 * Real.sqrt N + 8 * L) ≤ GaugeGroup.meanRadiusOf r :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc 6 * (h : ℝ) ^ 2 * (Real.sqrt N * c) + 8 * h * α
        ≤ 6 * (L : ℝ) ^ 2 * (Real.sqrt N * c) + 8 * L * c := by gcongr
      _ = c * (6 * L ^ 2 * Real.sqrt N + 8 * L) := by ring
      _ ≤ _ := hc'
  have hV₀ : S.MeanDomain hn (GaugeGroup.meanRadiusOf r) V₀.toConfig z :=
    hdom (hval fun μ x _ _ ↦ by simpa using hα)
  obtain ⟨-, -, Z, hZ, he, hZα⟩ := hclose ρ hρ le_rfl V₀.toConfig V.toConfig y h α
    (by have := S.three_le_L; omega)
    (fun b _ _ ↦ ⟨V₀.isGField_toConfig.val_mem b, V.isGField_toConfig.val_mem b⟩)
    (fun μ ν x hx ↦ (hPHS μ ν x hx).trans
      (((min_le_left _ _).trans (min_le_left _ _)).trans_eq (by rw [hLh])))
    (hval hV) (hαc.trans (((min_le_left _ _).trans (min_le_right _ _)).trans_eq (by rw [hLh])))
    (S.blockPt hn z)
  rw [Subgroup.coe_mul, Subgroup.coe_inv, mean_transport_of_meanDomain hr hG hn (hdom (hval hV)),
    mean_transport_of_meanDomain hr hG hn hV₀]
  refine ((congrArg (fun W : GLN ↦ ‖(W : Mat) - 1‖) he).trans_le
    (norm_expU_I_smul_sub_one_le hZ.1)).trans (hZα.trans_eq ?_)
  rw [hLh, hSL]

/-- **The transports of close fields, for the Core's two rules** (Core, `lem:close-transports` and
`lem:moved-transports`(ii), (iii)): there is a threshold `c > 0`, which depends on `G`, `r_G = r`
and `L` only, at which the rules `ax` and `m` (`TransportRule.ofRetained t`) have the bound
`‖V_𝔱(y, x) V_{0,𝔱}(y, x)⁻¹ - 1‖ ≤ 48 π L α` on every scale. -/
theorem exists_hasCloseTransports (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Scales, S.L = L →
      ∀ t : RetainedGauge.TransportRule, (ofRetained S hr hG t).HasCloseTransports c := by
  obtain ⟨c, hc, h⟩ := exists_hasCloseTransports_mean hr hG hL
  refine ⟨c, hc, fun S hS t ↦ ?_⟩
  cases t
  · exact hasCloseTransports_ax c
  · exact h S hS

end TransportRule

end WilsonLoop

end CoreLean

end
