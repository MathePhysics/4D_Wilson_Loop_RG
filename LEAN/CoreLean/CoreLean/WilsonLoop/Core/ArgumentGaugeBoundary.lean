module

public import CoreLean.WilsonLoop.Core.AnchorReactionBound
public import CoreLean.WilsonLoop.Core.ArgumentGaugeBlock

/-!
# Normalising a move at a boundary centre

Core, `eq:gauged-move`, `eq:link` and `lem:argument-gauge`. The principal
transformation takes the transports to those of its base. Multiplication
on the left by the chain transport of the base makes them trivial and
preserves the value at the determining point.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField RetainedVariational
  RetainedGauge RetainedGaugedBound RetainedAxialRepresentative RetainedInteriorParentChain
  MultiscaleAverages BlockPaths LatticePaths AxialReference PairConcrete AverageHolo

variable {N : ℕ} [NeZero N] {S : SeqDom} {p : BPt S}
  {U W : Config N (SequenceAverages.N0 S)}
  {u k : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- The change of normalisation in `def:gauged-move`. -/
theorem FollowsParents.relative (hu : FollowsParents S p U u) :
    FollowsParents S p W (u * principalAdmissibleTransformation S .mean U W) := by
  intro j hj x hx
  have hq := admissibleTransformationWith_chainRecursion S .mean
    (fun M : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ Logarithm.principalLog (M : Matrix (Fin N) (Fin N) ℂ))
    U W p hj _ (parent_mem_determining_block S p hj x hx) (parentCoordinate S j x)
  dsimp only at hq
  rw [← parentCoordinate_eq_ofs S (hj.trans_le p.property.1) x] at hq
  change principalAdmissibleTransformation S .mean U W _ =
    (transportFromParent S .mean U j x)⁻¹ * principalAdmissibleTransformation S .mean U W _ *
      transportFromParent S .mean W j x at hq
  rw [Pi.mul_apply, Pi.mul_apply, hu j hj x hx, hq]
  group

/-- The transformation of `eq:gauged-move` on a block, its value at the
determining point and the resulting configuration. -/
theorem argumentGauge_normalised (U : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) (p : BPt S) :
    let W := moveC U (aC S • H)
    let q := principalAdmissibleTransformation S .mean U W
    let g := blockChainTransport S U * q
    FollowsParents S p W g ∧ g (crd S 0 p.val.2) = q (crd S 0 p.val.2) ∧
      W.gauge g = (constraintChartMove S U H).gauge (blockChainTransport S U) := by
  intro W q g
  refine ⟨(FollowsParents.argument p U).relative, ?_, (Config.gauge_gauge W q _).symm⟩
  rw [show g = blockChainTransport S U * q from rfl, Pi.mul_apply,
    blockChainTransport_det_one, one_mul]

omit [NeZero N] in
/-- At an interior point of the determining set there are just the three
collar factors of `lem:kept-anchors`(ii). -/
theorem argumentGauge_centre {y : Site (SequenceAverages.N0 S)} (hu : u y = 1)
    {g₃ g₂ g₁ : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hk : k y = g₃⁻¹ * g₂⁻¹ * g₁⁻¹)
    {ε : ℝ} (hs : ε ≤ 1 / 16)
    (h₃ : ‖g₃.val - 1‖ ≤ ε) (h₂ : ‖g₂.val - 1‖ ≤ ε) (h₁ : ‖g₁.val - 1‖ ≤ ε) :
    AnchorBound ((u y)⁻¹ * k y) (8 * ε) := by
  rw [hu, inv_one, one_mul, hk]
  simpa using anchorReaction (Θ := 0) (a := 0) (E := 8 * ε) hs h₃ h₂ h₁ (by simp)

omit [NeZero N] in
/-- At an end of a boundary bond use the transport of the moved outer
configuration, normalised at the centre `y` of the given block. The last
factor at `x` is the inverse collar transformation of the third link.
The two bounds on `q` are those of `exists_move_of_move_chart`. -/
theorem argumentGauge_boundary {a : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {x y : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Δy p.val)
    (hy : S.ef y ∈ S.Δy p.val) (hu : FollowsParents S p U u)
    (ha : FollowsParents S p W a) (hy₀ : u y = 1)
    (hv : AdBound ((u x)⁻¹ * u y) 2)
    {g₃ g₂ g₁ : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hk : k x = g₃⁻¹ * g₂⁻¹ * a x * g₁⁻¹)
    {ε : ℝ} (hs : ε ≤ 1 / 256)
    (h₃ : ‖g₃.val - 1‖ ≤ ε) (h₂ : ‖g₂.val - 1‖ ≤ ε) (h₁ : ‖g₁.val - 1‖ ≤ ε)
    (h₀ : ‖(a y).val - 1‖ ≤ ε)
    (hq : ∀ z, S.ef z ∈ S.Δy p.val →
      ‖(principalAdmissibleTransformation S .mean U W z).val - 1‖ ≤ ε) :
    AnchorBound ((u x)⁻¹ * k x) (64 * ε) := by
  have he := (norm_nonneg _).trans h₀
  have near {v : (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : ‖v.val - 1‖ ≤ ε) :
      AnchorBound v (2 * ε) :=
    ⟨h.trans (by linarith only [he]), Units.norm_inv_sub_one_le_two_mul _ h
      (by linarith only [hs])⟩
  let f := fun z ↦ g₃⁻¹ * g₂⁻¹ * a z
  have hf : FollowsParents S p W f := ha.mul_left _
  have hsmall : AnchorBound ((u y)⁻¹ * f y) (8 * ε) := by
    rw [hy₀, inv_one, one_mul]
    refine AnchorBound.mono ?_ (((near h₃).inv.mul (near h₂).inv).mul (near h₀))
    linarith only [he, mul_le_mul_of_nonneg_right hs he,
      mul_le_mul_of_nonneg_right hs (sq_nonneg ε)]
  have hmid : AnchorBound ((u x)⁻¹ * f x) (4 * (8 * ε) + 12 * ε) := by
    rw [hu.argument_block hf hx hy]
    refine (hsmall.conjugate hv zero_le_two).argument_inside ?_ (near (hq x hx))
      (by linarith only [hs]) (by linarith only [hs])
    rw [show 4 * ε = 2 * (2 * ε) by ring]
    exact (near (hq y hy)).inv.conjugate hv zero_le_two
  rw [hk, ← mul_assoc]
  exact AnchorBound.mono (by linarith only [he, mul_le_mul_of_nonneg_right hs he])
    (hmid.mul (near h₁).inv)

end CoreLean.WilsonLoop

end
