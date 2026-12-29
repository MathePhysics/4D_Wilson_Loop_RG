module

public import CoreLean.RealWalkFamiliesII
public import CoreLean.WilsonLoop.Core.BlockSeminorm

/-!
# The real version of a family of walk terms

## Main statements

* `IsFamily.conj` conjugates a walk family on conjugation invariant domains.
* `IsFamily.realVersion` proves `lem:real-walk-families`(ii) on arbitrary Dirichlet domains.
* `exists_isFamily_not_isFamily_realVersion` exhibits failure of covariance for nonlinear
  actions on the complex line.

## Implementation notes

The conjugate family uses upstream's `conj_holo` for (W2). Taking the mean uses only
the block seminorms and the linear gauge action of the output kind.

## References

Core, `lem:real-walk-families`(ii), `def:fluctuation-activities`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.WalkTermFamily

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies
open ContinuousLinearMap

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD} {RW : ℕ}
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {F : WalkTermFamily hD RW N E₁ E₂}
  {κ₁ : ObjKind (N := N) (S := T) E₁} {κ₂ : ObjKind (N := N) (S := T) E₂}
  {G : GaugeGroup N} {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {B δ : ℝ} {p : ℤ}

/-- **The mean of two families with the same walks and bounds** satisfies (W1)–(W3)
with the same constants (Core, proof of `lem:real-walk-families`(ii)). -/
private theorem isWalkFamily_mean {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K K' : I → Quad T N → E₁ →L[ℂ] E₂}
    (hκ₂ : κ₂.IsBlockSeminorm) (hl : κ₂.IsLinearAction)
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (h' : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K') :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b (fun ι Φ ↦ (1 / 2 : ℂ) • (K ι Φ + K' ι Φ)) := by
  have havg (U : Config N (SequenceAverages.N0 T)) (y : Bp T) {a b : E₂} {r : ℝ}
      (ha : κ₂.blk U a y ≤ r) (hb : κ₂.blk U b y ≤ r) :
      κ₂.blk U ((1 / 2 : ℂ) • (a + b)) y ≤ r := by
    rw [hκ₂.smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [hκ₂.add_le U a b y]
  exact {
    b_nonneg := h.b_nonneg
    reads_last := fun ι Φ hΦ f ↦ by
      simp only [smul_apply, add_apply, ← h.reads_last ι Φ hΦ f, ← h'.reads_last ι Φ hΦ f]
    vanishes_first := fun ι Φ hΦ f y hy ↦
      le_antisymm (havg _ _ (h.vanishes_first ι Φ hΦ f y hy).le
        (h'.vanishes_first ι Φ hΦ f y hy).le) (hκ₂.nonneg _ _ _)
    bound := fun ι Φ hΦ f y hy ↦ havg _ _ (h.bound ι Φ hΦ f y hy) (h'.bound ι Φ hΦ f y hy)
    local_quad := fun ι Φ Φ' he ↦ by rw [h.local_quad ι Φ Φ' he, h'.local_quad ι Φ Φ' he]
    holo := fun ι U v _ _ _ φ hv ha ↦
      ((h.holo ι U v φ hv ha).add (h'.holo ι U v φ hv ha)).const_smul (c := (1 / 2 : ℂ))
    covariant := fun ι Φ u hu hΦ hΦu f ↦ by
      simp only [smul_apply, add_apply, h.covariant ι Φ u hu hΦ hΦu f,
        h'.covariant ι Φ u hu hΦ hΦu f, hl.map_smul, hl.map_add]
    majorant := h.majorant }

variable (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr)

/-- **The conjugated terms at conjugated quadruples** satisfy the same walk bounds
(Core, proof of `lem:real-walk-families`(ii)). -/
theorem IsFamily.conj (hG : G.LieInput) (h𝔔 : ConjInvariant 𝔔)
    (h : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ F.walk F.bound
      (fun ι Φ ↦ conjOp c₁ c₂ (F.term ι Φ.conj)) where
  b_nonneg := h.b_nonneg
  reads_last ι Φ hΦ f := by
    simp only [conjOp_apply, ← c₁.rest_star, ← h.reads_last ι Φ.conj (hΦ.conj h𝔔) (c₁.star f)]
  vanishes_first ι Φ hΦ f y hy := by
    rw [conjOp_apply, blk_star_conj]
    exact h.vanishes_first ι Φ.conj (hΦ.conj h𝔔) _ y hy
  bound ι Φ hΦ f y hy := by
    rw [conjOp_apply, blk_star_conj]
    simpa only [Quad.conj, c₁.blk_star] using h.bound ι Φ.conj (hΦ.conj h𝔔) (c₁.star f) y hy
  local_quad ι Φ Φ' he := congrArg _ (h.local_quad ι Φ.conj Φ'.conj he.conj)
  holo ι U v _ _ _ φ hv ha := conj_holo hG c₁ c₂ h𝔔 h ι U v φ hv ha
  covariant ι Φ u hu hΦ hΦu f := by
    have ha := hΦu.conj h𝔔
    rw [Quad.conj_gauge] at ha
    rw [conjOp_apply, conjOp_apply, Quad.conj_gauge, ← c₁.act_star,
      h.covariant ι Φ.conj (conjGauge u) (conjGauge_mem hu) (hΦ.conj h𝔔) ha,
      ← c₂.act_star, conjGauge_conjGauge]
  majorant := h.majorant

/-- **The real version preserves walks, bounds and constants** (Core,
`lem:real-walk-families`(ii)). The Core's adjoint action is linear, so covariance passes
to the mean. -/
theorem IsFamily.realVersion (hG : G.LieInput) (h𝔔 : ConjInvariant 𝔔)
    (hκ₂ : κ₂.IsBlockSeminorm) (hl : κ₂.IsLinearAction) (h : F.IsFamily G κ₁ κ₂ 𝔔 B p δ) :
    (F.realVersion c₁ c₂).IsFamily G κ₁ κ₂ 𝔔 B p δ :=
  isWalkFamily_mean hκ₂ hl h (h.conj c₁ c₂ hG h𝔔)

section Counterexample

open scoped ComplexConjugate

private def scalarKind (y : Bp T) (a : ℝ) : ObjKind (N := N) (S := T) ℂ where
  blk _ z x := if x = y then ‖z‖ else 0
  rest _ := id
  act _ z := (a : ℂ) * z ^ 5

private def scalarConj (y : Bp T) (a : ℝ) : (scalarKind (N := N) y a).ConjStr where
  star := conj
  lieC := ⊤
  star_star := Complex.conj_conj
  star_add := map_add _
  star_smul := map_mul _
  cont := Complex.continuous_conj
  blk_star _ z x := by simp [scalarKind]
  rest_star _ _ := rfl
  act_star _ _ := by simp [scalarKind]
  lieC_star _ _ := Submodule.mem_top

private theorem scalarKind_seminorm (y : Bp T) (a : ℝ) :
    (scalarKind (N := N) y a).IsBlockSeminorm where
  nonneg _ z x := by simp only [scalarKind]; split <;> positivity
  smul _ c z x := by simp [scalarKind, mul_ite]
  dominates _ := ⟨1, fun z ↦ by simp [scalarKind]⟩
  add_le _ z w x := by
    simp only [scalarKind]
    split
    · exact norm_add_le _ _
    · simp

private def scalarFamily (ω : RWalk hD RW) : WalkTermFamily hD RW N ℂ ℂ where
  Idx := Unit
  walk _ := ω
  bound _ := ‖1 + Complex.I‖
  term _ _ := (1 + Complex.I) • ContinuousLinearMap.id ℂ ℂ

/-- **Linearity in `lem:real-walk-families`(ii)**. On `ℂ` the constant term `(1 + i) id`
intertwines `z ↦ z^5` and `z ↦ -z^5/4` since `(1 + i)^4 = -4`, but its real version `id` fails
covariance even at the identity gauge. The Core's hypotheses include linearity of the adjoint
action. The two block norms are supported at determining points of the last and first cubes. -/
theorem exists_isFamily_not_isFamily_realVersion (G : GaugeGroup N) (ω : RWalk hD RW) :
    ∃ (κ₁ κ₂ : ObjKind (N := N) (S := T) ℂ) (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr)
      (F : WalkTermFamily hD RW N ℂ ℂ) (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N))
      (B : ℝ) (p : ℤ) (δ : ℝ), (∀ ι, F.walk ι = ω) ∧ ConjInvariant 𝔔 ∧ κ₂.IsBlockSeminorm ∧
      F.IsFamily G κ₁ κ₂ 𝔔 B p δ ∧ ¬ (F.realVersion c₁ c₂).IsFamily G κ₁ κ₂ 𝔔 B p δ := by
  classical
  have point {q : Cube T hM hR} (hq : (toDomainsDirichlet T hM hR hD).InD q) (r : ℕ) :
      ∃ y : Bp T, y.1 ∈ enl q (r + 4) := by
    obtain ⟨z, hz⟩ := exists_mem_enl hD hq 0
    have ht : GridDirichlet T hM hR Set.univ := Or.inl rfl
    refine ⟨⟨_, SFBounds.bc_mem_detB T z⟩, enl_mono q (by omega : 4 ≤ r + 4)
      (bc_mem_enl4_of_near ht (inD_of_inDdir T hM hR hD hq) ?_)⟩
    simpa only [enl, tcube, Set.mem_ofPred_eq, Nat.cast_zero, zero_add, one_mul] using hz
  obtain ⟨y₁, hl⟩ := point (last_inD ω) ω.last.2
  obtain ⟨y₂, hf⟩ := point (first_inD ω) ω.first.2
  refine ⟨scalarKind y₁ 1, scalarKind y₂ (-1 / 4), scalarConj y₁ 1, scalarConj y₂ (-1 / 4),
    scalarFamily ω, fun _ _ ↦ Set.univ, ‖1 + Complex.I‖, 0, 0, fun _ ↦ rfl,
    fun _ _ _ _ ↦ Set.mem_univ _,
    scalarKind_seminorm y₂ _, ?_, ?_⟩
  · refine { b_nonneg := fun _ ↦ norm_nonneg _
             reads_last := fun _ _ _ _ ↦ rfl
             vanishes_first := ?_
             bound := ?_
             local_quad := fun _ _ _ _ ↦ rfl
             holo := fun _ _ _ _ _ _ _ _ _ ↦ analyticAt_const
             covariant := ?_
             majorant := ?_ }
    · intro _ _ _ _ x hx
      have h : x ≠ y₂ := fun e ↦ hx (e.symm ▸ hf)
      simp [scalarKind, h]
    · intro _ _ _ z x _
      simp only [zpow_ofNat, pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero, one_mul,
        scalarKind, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hx hy
      · simp [scalarFamily]
      · exact (hy hl).elim
      · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · simp
    · intro _ _ _ _ _ _ z
      change (1 + Complex.I) * ((1 : ℝ) * z ^ 5) =
        ((-1 / 4 : ℝ) : ℂ) * ((1 + Complex.I) * z) ^ 5
      have hi : (1 + Complex.I) ^ 4 = -4 := by norm_num [Complex.ext_iff, pow_succ]
      rw [mul_pow, pow_succ (1 + Complex.I) 4, hi]
      push_cast
      ring
    · intro _ _ (s : Finset Unit) _
      exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun _ : Unit ↦ ‖1 + Complex.I‖)
        (Finset.subset_univ s)
        (fun _ _ _ ↦ norm_nonneg (1 + Complex.I))).trans (by simp)
  · intro bad
    let Φ : Quad T N := ⟨1, 0, 0, 0⟩
    have eqn := bad.covariant () Φ (fun _ ↦ 1) (fun _ ↦ G.complexified.one_mem)
      (fun _ _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ _ ↦ Set.mem_univ _) 1
    let R : ℂ → ℂ := fun z ↦ 1 / 2 * ((1 + Complex.I) * z + conj ((1 + Complex.I) * conj z))
    have hreal : ∀ z, R z = z := by
      intro z
      simp only [R, map_mul, map_add, map_one, Complex.conj_I, Complex.conj_conj]
      ring
    change R ((1 : ℝ) * (1 : ℂ) ^ 5) = ((-1 / 4 : ℝ) : ℂ) * (R 1) ^ 5 at eqn
    norm_num [hreal, Complex.ext_iff] at eqn

end Counterexample

end CoreLean.WilsonLoop.WalkTermFamily
