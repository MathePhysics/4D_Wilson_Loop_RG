module

public import CoreLean.ParametrixII
public import CoreLean.SBW41

@[expose] public section

/-! # Generic constructions of families of walk terms for `lem:g-walks`

* `IsWalkFamily.comp_left`, `IsWalkFamily.comp_right`: a family composed with a fixed operator `M` which is bounded in
  the block norms (`κ'.blk (Mg) ≤ c κ.blk g`), commutes with the `G^c` action and, on the right, with the restrictions,
  is a family with the constant multiplied by `c` (the projection `π` onto `𝔤^c`, the component maps of `1`-forms);
  `IsWalkExpansion.comp_left`, `IsWalkExpansion.comp_right`: the expansions.
* `oneCubeG`, `one_cube_family_gen`: the terms of one cube between arbitrary spaces of finite dimension
  (`one_cube_family` for `0`-forms), from `walk_calculus_i`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Compose

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₀ E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
variable {κ₀ : ObjKind (S := S) E₀} {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂} {κ₃ : ObjKind (S := S) E₃}
variable {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}

open Classical in
/-- **A family followed by a bounded covariant operator.** -/
theorem IsWalkFamily.comp_left (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (M : E₂ →L[ℂ] E₃) {c : ℝ} (hc : 0 ≤ c)
    (hblk : ∀ U g y, κ₃.blk U (M g) y ≤ c * κ₂.blk U g y) (hnn : ∀ U g y, 0 ≤ κ₃.blk U g y)
    (hact : ∀ u : Fine → GLN, (∀ x, u x ∈ G.complexified) → ∀ g, M (κ₂.act u g) = κ₃.act u (M g)) :
    IsWalkFamily G κ₁ κ₃ 𝔔 (c * B) p δ ω (fun ι => c * b ι) (fun ι Φ => M.comp (K ι Φ)) := by
  refine ⟨fun ι => mul_nonneg hc (h.b_nonneg ι), fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' hE => by rw [h.local_quad ι Φ Φ' hE],
    fun ι U v W _ _ φ hv hΦ => analyticAt_const.clm_comp (h.holo ι U v φ hv hΦ),
    fun ι Φ u hu hΦ hΦu f => ?_, fun q r s hs => ?_⟩
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [← h.reads_last ι Φ hΦ f]
  · refine le_antisymm ?_ (hnn _ _ _)
    calc κ₃.blk Φ.U (M (K ι Φ f)) y ≤ c * κ₂.blk Φ.U (K ι Φ f) y := hblk _ _ _
      _ = 0 := by rw [h.vanishes_first ι Φ hΦ f y hy, mul_zero]
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    calc κ₃.blk Φ.U (M (K ι Φ f)) y ≤ c * κ₂.blk Φ.U (K ι Φ f) y := hblk _ _ _
      _ ≤ c * (b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') :=
          mul_le_mul_of_nonneg_left (h.bound ι Φ hΦ f y hy) hc
      _ = _ := by ring
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [h.covariant ι Φ u hu hΦ hΦu f, hact u hu]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.majorant q r s hs) hc

open Classical in
/-- **A bounded covariant operator followed by a family**, the operator commuting with the restrictions. -/
theorem IsWalkFamily.comp_right (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (M : E₀ →L[ℂ] E₁) {c : ℝ} (hc : 0 ≤ c)
    (hblk : ∀ U f y, κ₁.blk U (M f) y ≤ c * κ₀.blk U f y)
    (hrest : ∀ X f, κ₁.rest X (M f) = M (κ₀.rest X f))
    (hact : ∀ u : Fine → GLN, (∀ x, u x ∈ G.complexified) → ∀ f, M (κ₀.act u f) = κ₁.act u (M f)) :
    IsWalkFamily G κ₀ κ₂ 𝔔 (c * B) p δ ω (fun ι => c * b ι) (fun ι Φ => (K ι Φ).comp M) := by
  refine ⟨fun ι => mul_nonneg hc (h.b_nonneg ι), fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' hE => by rw [h.local_quad ι Φ Φ' hE],
    fun ι U v W _ _ φ hv hΦ => (h.holo ι U v φ hv hΦ).clm_comp analyticAt_const,
    fun ι Φ u hu hΦ hΦu f => ?_, fun q r s hs => ?_⟩
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [← hrest]
    exact h.reads_last ι Φ hΦ (M f)
  · exact h.vanishes_first ι Φ hΦ (M f) y hy
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    have hsp : 0 ≤ WalkLocal.vectorBlockSpacing S y.1 ^ p :=
      zpow_nonneg (vectorBlockSpacing_pos S y.1).le p
    refine (h.bound ι Φ hΦ (M f) y hy).trans ?_
    calc b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U (M f) y'
        ≤ b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (c * κ₀.blk Φ.U f y') := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_)
            (mul_nonneg (h.b_nonneg ι) hsp)
          exact mul_le_mul_of_nonneg_left (hblk _ _ _) (Real.exp_pos _).le
      _ = c * b ι * WalkLocal.vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₀.blk Φ.U f y' := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y' _ => by ring
  · simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [hact u hu]
    exact h.covariant ι Φ u hu hΦ hΦu (M f)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.majorant q r s hs) hc

/-- The expansion of a family followed by an operator. -/
lemma IsWalkExpansion.comp_left {Φ : Quad S N} {Kop : E₁ →L[ℂ] E₂} (h : IsWalkExpansion K Φ Kop)
    (M : E₂ →L[ℂ] E₃) : IsWalkExpansion (fun ι Φ => M.comp (K ι Φ)) Φ (M.comp Kop) :=
  fun f => (h f).mapL M

/-- The expansion of an operator followed by a family. -/
lemma IsWalkExpansion.comp_right {Φ : Quad S N} {Kop : E₁ →L[ℂ] E₂} (h : IsWalkExpansion K Φ Kop)
    (M : E₀ →L[ℂ] E₁) : IsWalkExpansion (fun ι Φ => (K ι Φ).comp M) Φ (Kop.comp M) :=
  fun f => h (M f)

end Compose

section OneCube

open scoped Classical

variable {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₂]

/-- The term of one cube as a continuous linear map between arbitrary spaces, `0` off `𝒟`. -/
def oneCubeG {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
    (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
      Config N (SequenceAverages.N0 S) → E₁ →ₗ[ℂ] E₂) (q : Cube S hM hR) (Φ : Quad S N) : E₁ →L[ℂ] E₂ :=
  if hq : (toDomainsDirichlet S hM hR hD).InD q then LinearMap.toContinuousLinearMap (op q hq Φ.U) else 0

/-- **The terms of one cube between arbitrary spaces form a family of walk terms on `𝔔_w`** with the walks `((□, r))`,
an expansion of their sum, given locality on the bonds of `□̃⁵`, holomorphy along the moves, covariance and the block
bound in `□̃^{r+4}` at the configurations small on `□̃⁹`. -/
theorem one_cube_family_gen {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
    (G : GaugeGroup N) (r : ℕ) (hr : r ≤ RW)
    (κ₁ : ObjKind (N := N) (S := S) E₁) (κ₂ : ObjKind (N := N) (S := S) E₂) (cw b : ℝ) (p : ℤ) (δ : ℝ) (hb : 0 ≤ b)
    (hδ : 0 < δ) (hn : ∀ U f y, 0 ≤ κ₁.blk U f y)
    (h0 : ∀ U X, HasBlockBound κ₁ κ₂ U ((0 : E₁ →L[ℂ] E₂) : E₁ → E₂) X b p δ)
    (hact0 : ∀ u, κ₂.act u 0 = 0)
    (op : ∀ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q →
      Config N (SequenceAverages.N0 S) → E₁ →ₗ[ℂ] E₂)
    (hloc : ∀ q hq (U U' : Config N (SequenceAverages.N0 S)),
      (∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) → op q hq U = op q hq U')
    (hholo : ∀ q hq (U : Config N (SequenceAverages.N0 S)) v, Quad.move U v ∈ QSmall G cw 9 q →
      ∀ f, AnalyticAt ℂ (fun v' => op q hq (Quad.move U v').U f) v)
    (hcov : ∀ q hq (Φ : Quad S N) (u : Fine → GLN), (∀ x, u x ∈ G.complexified) →
      Φ ∈ QSmall G cw 9 q → Φ.gauge u ∈ QSmall G cw 9 q →
      ∀ f, op q hq (Φ.U.gauge u) (κ₁.act u f) = κ₂.act u (op q hq Φ.U f))
    (hbb : ∀ q hq (Φ : Quad S N), Φ ∈ QSmall G cw 9 q →
      HasBlockBound κ₁ κ₂ Φ.U (op q hq Φ.U) (enl q (r + 4)) b p δ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, r)]) ∧
      IsWalkFamily G κ₁ κ₂ (Qw (hM := hM) (hR := hR) (N := N) G cw) b p δ ω (fun _ => b)
        (fun q => oneCubeG hD op q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD op q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q), oneCubeG hD op q Φ) := by
  refine walk_calculus_i G r hr κ₁ κ₂ (Qw (hM := hM) (hR := hR) (N := N) G cw) b p δ (oneCubeG hD op) hb hδ
    hn ?_ ?_ ?_ ?_
  · intro q Φ Φ' h
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · rw [dif_pos hq, dif_pos hq]
      have h5 : enl q 5 ⊆ enl q (r + 9) := tcube_mono S q.1 _ (by omega)
      rw [hloc q hq Φ.U Φ'.U fun μ x hx hx' => (h.2.1 μ x (h5 hx) (h5 hx')).1]
    · rw [dif_neg hq, dif_neg hq]
  · intro q U v hΦ
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq]
      exact WalkLocal.triple_linear_family_analyticAt (F := fun v' => op q hq (Quad.move U v').U)
        (hholo q hq U v (adm_qsmall hq r hΦ))
    · simp only [dif_neg hq]
      exact analyticAt_const
  · intro q Φ u hu hΦ hΦ' f
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq, LinearMap.coe_toContinuousLinearMap']
      exact hcov q hq Φ u hu (adm_qsmall hq r hΦ) (adm_qsmall hq r hΦ') f
    · simp only [dif_neg hq, ContinuousLinearMap.zero_apply]
      exact (hact0 u).symm
  · intro q Φ hΦ
    unfold oneCubeG
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · simp only [dif_pos hq, LinearMap.coe_toContinuousLinearMap']
      exact hbb q hq Φ (adm_qsmall hq r hΦ)
    · simp only [dif_neg hq]
      exact h0 Φ.U _

end OneCube

end WalkFamilies
end CoreLean

end
