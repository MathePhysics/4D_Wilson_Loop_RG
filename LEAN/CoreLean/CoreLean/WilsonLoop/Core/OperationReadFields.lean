module

public import CoreLean.WilsonLoop.Core.BoundaryBondBlocks
public import CoreLean.WilsonLoop.Core.BoundaryCut
public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.Core.CubeSystemMargins
public import CoreLean.WilsonLoop.Core.OperationReadField
public import CoreLean.WilsonLoop.Core.TermActionCut

/-!
# The boundary fields and the rotation of the pieces of an operation

Core, `def:term-pieces`(iii), `lem:component-rotation`, `lem:chain-boundary-fields`, `lem:anchor-reaction`: the rotation and the boundary fields with which the terms of the old action read the third configuration are admissible for these terms, and they are holomorphic in the parameters and the member.

* `eventually_mem_lieC_line`: values in `𝔤` at the real members continue to values in `𝔤^c` near the segment, uniformly in a parameter.
* `OperationFamily.isReadRotation_of_bounds`: the bounds of the scale `n` suffice for the terms of all scales.
* `forSmall_readFieldAt`: the boundary field at one bond, after the transformation `t`.
* `forSmall_readFields`: **the boundary fields of the pieces and the bounds of the rotation**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label ParamExp Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The radii of the boundary fields are positive for small couplings. -/
theorem forSmall_fieldRadii_pos (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ ∀ i, 0 < S.Φ.c.boundaryFieldRadius i := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  obtain ⟨γ₅, k₀, k₁, H⟩ := exists_gamma_turn T (by linarith only [h₁]) (by linarith only [h₁, h₂]) (cR := 1) (C₁ := 0) (C₂ := 0) (C₃ := 0) (τ := 1) K.hcθ.1 K.hcθ.2.1 one_pos le_rfl le_rfl le_rfl one_pos
  refine ⟨γ₅, k₀, k₁, fun γ hγ hγ' {a C} ha n S _ _ _ i ↦ ?_⟩
  have hL : 4 ≤ C.L := by
    rw [S.hCL]
    exact (by norm_num : 4 ≤ 28).trans B.hL
  rw [(S.hturn i).2]
  exact ((H γ hγ hγ' ha hL).1 i).2.2.1

namespace OperationFamily

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n)

/-- **The bounds of the scale `n` suffice for the boundary terms of all scales** (Core, `eq:rotation-bound`, `eq:anchor-rotation`, `eq:boundary-field-bound`): a term of a scale `j < n` has the margin `7/8`, and its radii are at least twice those of the scale `n`. -/
theorem isReadRotation_of_bounds {j : Fin n} {X : Finset (C.pi (j + 1) (S.ℓ.succ_le_k j)).Idx} (hθ : ∀ i, 0 < S.Φ.c.rotationRadius i) (hD : ∀ i, 0 < S.Φ.c.boundaryFieldRadius i) (hsup : (S.t.1.bFamily j).support X ⊆ S.A.readSites) {r : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : ScaleForms N C.size}
    (hr : ∀ x, r x ∈ G.complexified ∧ (x ∉ S.A.readSites ∩ S.ℓ.support → r x = 1) ∧
      (∀ i, 1 ≤ i → i ≤ n → (x ∈ S.ℓ.rotationLayers n S.ℓ.ord_le i ∨ i = 1) → x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1) → AdBound (r x) (1 + S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i))) ∧
      ∀ q ∈ S.ℓ.relics, x ∈ C.relicAnchors q → AnchorBound (r x) (C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1)))
    (hh : ∀ i ∈ Finset.Icc 1 n, ∀ μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i → h i μ x ∈ G.lieC ∧ ‖h i μ x‖ < S.Φ.c.boundaryFieldRadius i * (1 + 2⁻¹ ^ (n - i)) / 2) :
    S.Φ.IsReadRotation S.t.1 j X r fun i ↦ h (i + 1) := by
  have hjn : (j : ℕ) + 1 ≤ n := j.2
  have hmargin {i : ℕ} (hi : i ≤ (j : ℕ) + 1) : (2⁻¹ : ℝ) ^ (n - i) ≤ StepFrame.readMargin n (j + 1) * 2⁻¹ ^ ((j : ℕ) + 1 - i) := by
    unfold StepFrame.readMargin
    split_ifs with e
    · rw [e, one_mul]
    · have h₁ : (j : ℕ) + 1 - i + 1 ≤ n - i := by omega
      have h₂ : (2⁻¹ : ℝ) ^ (n - i) ≤ 2⁻¹ ^ ((j : ℕ) + 1 - i + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h₁
      have h₃ : (0 : ℝ) < 2⁻¹ ^ ((j : ℕ) + 1 - i) := by positivity
      rw [pow_succ] at h₂
      linarith only [h₂, h₃]
  refine { off := fun x hx ↦ (hr x).2.1 fun h' ↦ hx (Finset.mem_inter.1 h').2, rotation := fun x _ ↦ ⟨(hr x).1, fun i h₁ hij hxi hxi' ↦ ?_⟩, anchor := fun q hq x hx _ ↦ ?_, field := fun i μ x hx ↦ ?_ }
  · have hin : i ≤ n := hij.trans hjn
    have hxi₁ : x ∈ S.ℓ.rotationLayers n S.ℓ.ord_le i ∨ i = 1 := by
      rw [Label.rotationLayers, ite_eq_left hij] at hxi
      rw [Label.rotationLayers, ite_eq_left hin]
      exact hxi
    have hxi₂ : x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1) := by
      rcases hij.lt_or_eq with hlt | heq
      · rw [Label.rotationLayers, ite_eq_left (Nat.succ_le_of_lt hlt)] at hxi'
        rw [Label.rotationLayers, ite_eq_left ((Nat.succ_le_of_lt hlt).trans hjn)]
        exact hxi'
      · rw [Label.rotationLayers, ite_eq_right (by omega)] at hxi'
        have key (m : ℕ) (hm : m ≤ C.k) (e : m = i) (hmx : x ∉ S.ℓ.innerΛ m hm) : x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1) := by
          subst e
          rcases hin.lt_or_eq with hlt' | rfl
          · rw [Label.rotationLayers, ite_eq_left (Nat.succ_le_of_lt hlt')]
            exact fun h' ↦ hmx (S.ht.nested _ hlt' h')
          · rw [Label.rotationLayers, ite_eq_right (by omega)]
            exact hmx
        exact key _ _ heq.symm hxi'
    refine ((hr x).2.2.1 i h₁ hin hxi₁ hxi₂).mono ?_
    have h₄ : S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i) ≤ S.Φ.c.rotationRadius i * (StepFrame.readMargin n (j + 1) * 2⁻¹ ^ ((j : ℕ) + 1 - i)) := mul_le_mul_of_nonneg_left (hmargin hij) (hθ i).le
    change 1 + S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i) ≤ 1 + StepFrame.readMargin n (j + 1) * S.Φ.c.rotationRadius i * 2⁻¹ ^ ((j : ℕ) + 1 - i)
    linarith only [h₄]
  · have hq₀ := S.ℓ.mem_nearRelics.1 hq
    have hq₁ : q ∈ S.ℓ.relics := hq₀.1
    have hq₂ : q.1 ≤ (j : ℕ) + 1 := hq₀.2.1
    refine ((hr x).2.2.2 q hq₁ hx).mono ?_
    have h₄ : C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1) ≤ C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * (StepFrame.readMargin n (j + 1) * 2⁻¹ ^ ((j : ℕ) + 1 - q.1)) :=
      mul_le_mul_of_nonneg_left (hmargin hq₂) (mul_nonneg C.anchorConst_pos.le (S.Φ.c.collection.ρ₂_pos q.1).le)
    linarith only [h₄]
  · have hi : (i : ℕ) + 1 ≤ (j : ℕ) + 1 := i.2
    obtain ⟨h₁, h₂⟩ := hh ((i : ℕ) + 1) (Finset.mem_Icc.2 ⟨Nat.le_add_left 1 _, hi.trans hjn⟩) μ x ⟨hx.1, hsup (Finset.mem_inter.1 hx.2.1).1, hsup (Finset.mem_inter.1 hx.2.2).1⟩
    refine ⟨h₁, h₂.trans_le ?_⟩
    have h₄ : S.Φ.c.boundaryFieldRadius ((i : ℕ) + 1) * 2⁻¹ ^ (n - ((i : ℕ) + 1)) ≤ S.Φ.c.boundaryFieldRadius ((i : ℕ) + 1) * (StepFrame.readMargin n (j + 1) * 2⁻¹ ^ ((j : ℕ) + 1 - ((i : ℕ) + 1))) := mul_le_mul_of_nonneg_left (hmargin hi) (hD _).le
    change S.Φ.c.boundaryFieldRadius ((i : ℕ) + 1) * (1 + 2⁻¹ ^ (n - ((i : ℕ) + 1))) / 2 ≤ S.Φ.c.boundaryFieldRadius ((i : ℕ) + 1) * (1 + StepFrame.readMargin n (j + 1) * 2⁻¹ ^ ((j : ℕ) + 1 - ((i : ℕ) + 1))) / 2
    linarith only [h₄]

end OperationFamily

/-- **The boundary field at one bond, after the transformation `t`** (Core, `eq:read-boundary-field`, `eq:boundary-field-bound`): it is below the radius of the scale `n` with the margin one. -/
theorem forSmall_readFieldAt [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ (e₁ : OperationConstants G B → ℕ) (ϑc : OperationConstants G B → ℝ), (∀ K, e₁ K = e₁ K.sizeFree) ∧ (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ e₁ K ≤ K.e → S.HasFirstCentre S.D (ϑc K) → S.HasThirdField → S.IsFreshTerm →
    ∀ (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size) (Wp : ℝ → Config N C.size), S.IsArgumentRotation g η → S.IsPlain (S.v Complex.I).f (fun x ↦ (S.v x).F.pairConfig) S.D Wp →
    ∀ w : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.readSites ∩ S.ℓ.support, S.IsNearArgument (1 / 64) (y * Complex.I) x (w (y * Complex.I) x)) →
    ∀ i, 1 ≤ i → i ≤ n → ∀ μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i → ∃ H : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → Matrix (Fin N) (Fin N) ℂ,
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) ∧ ‖Ad (S.readGauge w (y * Complex.I) x) (H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I))‖ < S.Φ.c.boundaryFieldRadius i * (1 + 2⁻¹ ^ (n - i)) / 2) ∧
      ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), H (pieceParameterLine q.1 q.2, q.2) ∈ G.lie ∧ H (pieceParameterLine q.1 q.2, q.2) = S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) i μ x := by
  obtain ⟨e₁, ϑc, he₁, hϑc, hout⟩ := forSmall_outerReadField B
  refine ⟨e₁, ϑc, he₁, hϑc, ?_⟩
  refine ((((forSmall_innerReadField B).and hout).and (forSmall_argGauge_ad B)).and ((forSmall_roomRadii B).and (forSmall_fieldRadii_pos B))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hin, hout⟩, had⟩, ⟨hθ, _⟩, hD⟩ he hfc hthird hfresh g η Wp hg hWp w hw i h₁ hi μ x hb
  have hxs : x ∈ S.ℓ.support := (S.t.1.formation.ends_mem_support hb.1).1
  have hx : x ∈ S.A.readSites ∩ S.ℓ.support := Finset.mem_inter.2 ⟨hb.2.1, hxs⟩
  have hgauge (z : ℂ) : S.readGauge w z x = w z x := cutRot_of_mem hx
  have hDi : 0 < S.Φ.c.boundaryFieldRadius i := hD i
  obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = 2⁻¹ ^ (n - i) := ⟨_, rfl⟩
  have hb₀ : 0 < b := hbd ▸ by positivity
  have hb₁ : b ≤ 1 := hbd ▸ pow_le_one₀ (by norm_num) (by norm_num)
  have hsq : b * b ≤ b := mul_le_of_le_one_left hb₀.le hb₁
  -- the room at the first end of the bond
  have hroom : S.room x ≤ b := by
    have hM : (C.L + 9) * C.M₂ ≤ C.M := by
      have hL : 28 ≤ C.L := by
        rw [S.hCL]
        exact B.hL
      have h₂ : 2 * C.L ≤ C.L * C.L := Nat.mul_le_mul_right C.L ((by norm_num : 2 ≤ 28).trans hL)
      have h₃ : C.L + 9 ≤ C.L ^ 2 := by
        rw [pow_two]
        omega
      exact (Nat.mul_le_mul_right C.M₂ h₃).trans C.L_sq_mul_M₂_le_M
    have hsc : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ i := by
      by_contra h
      exact (S.t.1.formation.ends_notMem_Λ hM hb.1).1 (S.ℓ.Ω_succ_subset_Λ i (S.ℓ.le_sc_iff.1 (not_le.1 h)))
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x) := ⟨_, rfl⟩
    have hmi : m ≤ i := hm ▸ max_le h₁ hsc
    have h₂ : S.room x ≤ S.Φ.c.rotationRadius m * 2⁻¹ ^ (n - m) := hm ▸ Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have h₃ : S.Φ.c.rotationRadius m * 2⁻¹ ^ (n - m) ≤ 1 * 2⁻¹ ^ (n - i) := mul_le_mul (hθ m).2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity) zero_le_one
    rw [one_mul, ← hbd] at h₃
    exact h₂.trans h₃
  have hnum : 2 * (1 / 64 * b) + (1 / 64 * b) ^ 2 ≤ 3 / 64 * b := by
    rw [pow_two]
    linarith only [hsq, hb₀]
  have hr : 1 / 64 * S.room x ≤ 1 / 64 * b := mul_le_mul_of_nonneg_left hroom (by norm_num)
  by_cases hxr : x ∈ S.ξ.region
  · obtain ⟨H, k₁, k₂⟩ := hin hthird hfresh i h₁ hi μ x hb hxr
    refine ⟨H, fun y hy ↦ ⟨(k₁ y hy).1, ?_⟩, k₂ (fun r ↦ η r) Wp⟩
    have h₂ : AdBound (w (y * Complex.I) x) (1 + 3 / 64 * b) := (((hw y hy x hx).inner hxr).mono hr).adBound hnum (by positivity)
    have h₃ := (h₂ (H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I))).1
    have h₄ := (k₁ y hy).2.2
    have h₅ := mul_le_mul (show 1 + 3 / 64 * b ≤ 2 by linarith only [hb₁]) h₄ (norm_nonneg _) zero_le_two
    have h₆ : 0 < S.Φ.c.boundaryFieldRadius i * b := mul_pos hDi hb₀
    rw [hgauge, ← hbd]
    linarith only [h₃, h₅, h₆, hDi]
  · obtain ⟨H, k₁, k₂⟩ := hout he hfc hthird g η Wp hg hWp i h₁ hi μ x hb hxr
    refine ⟨H, fun y hy ↦ ⟨(k₁ y hy).1, ?_⟩, k₂⟩
    have hxg : x ∈ S.gaugeSites := Finset.mem_sdiff.2 ⟨hx, hxr⟩
    obtain ⟨t, ht⟩ : ∃ t : (Matrix (Fin N) (Fin N) ℂ)ˣ, t = w (y * Complex.I) x := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : (Matrix (Fin N) (Fin N) ℂ)ˣ, κ = S.argGauge (y * Complex.I) x := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : Matrix (Fin N) (Fin N) ℂ, e = η (y * Complex.I) i μ x := ⟨_, rfl⟩
    obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Matrix (Fin N) (Fin N) ℂ, H₀ = H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) := ⟨_, rfl⟩
    have h₂ : AdBound (t * κ) (1 + 3 / 64 * b) := by
      rw [ht, hκ]
      exact (((hw y hy x hx).outer hxr).mono hr).adBound hnum (by positivity)
    have hκ₄ : AdBound κ 4 := hκ ▸ had hthird y hy x hxg
    have h₃ : ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad t Z‖ ≤ 8 * ‖Z‖ := fun Z ↦ by
      have e₁ : Ad t Z = Ad (t * κ) (Ad κ⁻¹ Z) := by rw [← Ad_mul, mul_inv_cancel_right]
      have e₂ := (h₂ (Ad κ⁻¹ Z)).1
      have e₃ := mul_le_mul (show 1 + 3 / 64 * b ≤ 2 by linarith only [hb₁]) (hκ₄ Z).2 (norm_nonneg _) zero_le_two
      rw [e₁]
      linarith only [e₂, e₃]
    have h₄ : ‖H₀ - Ad κ e‖ ≤ 1 / 1024 * (S.Φ.c.boundaryFieldRadius i * b) := by
      rw [hH₀, hκ, he, hbd]
      exact (k₁ y hy).2.2
    have h₅ : ‖e‖ < S.Φ.c.boundaryFieldRadius i * (1 + 7 / 8 * b) / 2 := by
      rw [he, hbd]
      exact (hg.field y hy i h₁ hi μ x hb hxr).2
    have h₆ : Ad t H₀ = Ad t (H₀ - Ad κ e) + Ad (t * κ) e := by rw [Ad_mul, ← Ad_add, sub_add_cancel]
    have h₇ : ‖Ad (t * κ) e‖ ≤ (1 + 3 / 64 * b) * (S.Φ.c.boundaryFieldRadius i * (1 + 7 / 8 * b) / 2) := (h₂ e).1.trans (mul_le_mul_of_nonneg_left h₅.le (by positivity))
    have h₈ : S.Φ.c.boundaryFieldRadius i * (b * b) ≤ S.Φ.c.boundaryFieldRadius i * b := mul_le_mul_of_nonneg_left hsq hDi.le
    have h₉ : 0 < S.Φ.c.boundaryFieldRadius i * b := mul_pos hDi hb₀
    have h₁₀ := norm_add_le (Ad t (H₀ - Ad κ e)) (Ad (t * κ) e)
    have h₁₁ := h₃ (H₀ - Ad κ e)
    rw [hgauge, ← hbd, ← ht, ← hH₀, h₆]
    linarith only [h₇, h₈, h₉, h₁₀, h₁₁, h₄]

/-- **The boundary fields of the pieces and the bounds of the rotation** (Core, `lem:component-rotation`, `lem:chain-boundary-fields`, `lem:anchor-reaction`): the fields `Ad_t h₀` at the real points continue to the family, and they and
the rotation `tκg` are admissible for the old terms which read the set `D_*`. -/
theorem forSmall_readFields [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ κr : OperationConstants G B → ℝ, (∀ K, 0 < κr K) ∧ OperationConstants.IsBoundaryFree κr ∧ ∃ (e₁ : OperationConstants G B → ℕ) (ϑc : OperationConstants G B → ℝ), (∀ K, e₁ K = e₁ K.sizeFree) ∧ (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ e₁ K ≤ K.e → S.HasFirstCentre S.D (ϑc K) → S.HasThirdField →
    ∀ (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size) (Wp : ℝ → Config N C.size), S.IsArgumentRotation g η → S.IsPlain (S.v Complex.I).f (fun x ↦ (S.v x).F.pairConfig) S.D Wp → S.IsFreshTerm →
    ∀ w : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) → (∀ᶠ x : ℝ in 𝓝 0, ∀ y, w x y ∈ G.carrier) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.readSites ∩ S.ℓ.support, S.IsNearArgument (κr K) (y * Complex.I) x (w (y * Complex.I) x)) →
    ∃ h : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → ScaleForms N C.size,
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i μ x, AnalyticAt ℂ (fun q ↦ h q i μ x) (pieceParameterLine S.s (y * Complex.I), y * Complex.I)) ∧ (∀ i, n < i → ∀ q μ x, h q i μ x = 0) ∧
      (∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), (∀ i μ y, h (pieceParameterLine q.1 q.2, q.2) i μ y ∈ G.lie) ∧ ∀ i μ y, (μ, y) ∈ S.t.1.readBonds S.A.readSites i →
        h (pieceParameterLine q.1 q.2, q.2) i μ y = Ad (S.readGauge w q.2 y) (S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) i μ y)) ∧
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I), ∀ j : Fin n, ∀ X ∈ S.ℓ.boundaryDomains j, (S.t.1.bFamily j).support X ⊆ S.A.readSites →
        S.Φ.IsReadRotation S.t.1 j X (S.readGauge w q.2 * S.rotation g q.2) fun i ↦ h (pieceParameterLine q.1 q.2, q.2) (i + 1) := by
  obtain ⟨e₁, ϑc, he₁, hϑc, hfield⟩ := forSmall_readFieldAt B
  refine ⟨fun _ ↦ 1 / 64, fun _ ↦ by norm_num, fun _ ↦ rfl, e₁, ϑc, he₁, hϑc, ?_⟩
  refine ((hfield.and (forSmall_readRotation B)).and ((forSmall_roomRadii B).and (forSmall_fieldRadii_pos B))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨hat, hrot⟩, ⟨hθ, _⟩, hD⟩ he hfc hthird g η Wp hg hWp hfresh w hwa hwr hw
  classical
  have hG : G.LieInput := B.hG
  have hex (i : ℕ) (μ : Fin 4) (x : Site C.size) : ∃ H : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → Matrix (Fin N) (Fin N) ℂ, (1 ≤ i ∧ i ≤ n) ∧ (μ, x) ∈ S.t.1.readBonds S.A.readSites i →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) ∧ ‖Ad (S.readGauge w (y * Complex.I) x) (H (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I))‖ < S.Φ.c.boundaryFieldRadius i * (1 + 2⁻¹ ^ (n - i)) / 2) ∧
      ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), H (pieceParameterLine q.1 q.2, q.2) ∈ G.lie ∧ H (pieceParameterLine q.1 q.2, q.2) = S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) i μ x := by
    by_cases hb : (1 ≤ i ∧ i ≤ n) ∧ (μ, x) ∈ S.t.1.readBonds S.A.readSites i
    · obtain ⟨H, h₁, h₂⟩ := hat he hfc hthird hfresh g η Wp hg hWp w hw i hb.1.1 hb.1.2 μ x hb.2
      exact ⟨H, fun _ ↦ ⟨h₁, h₂⟩⟩
    · exact ⟨0, fun h ↦ (hb h).elim⟩
  choose H hH using hex
  obtain ⟨h, hdef⟩ : ∃ h : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ → ScaleForms N C.size, ∀ q i μ x, h q i μ x = if (1 ≤ i ∧ i ≤ n) ∧ (μ, x) ∈ S.t.1.readBonds S.A.readSites i then Ad (S.readGauge w q.2 x) (H i μ x q) else 0 := ⟨_, fun _ _ _ _ ↦ rfl⟩
  have hidx {i : ℕ} {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ S.t.1.readBonds S.A.readSites i) : 1 ≤ i ∧ i ≤ n := by
    obtain ⟨h₁, h₂, -⟩ := S.t.1.formation.exists_of_mem_boundaryBonds hb.1
    exact ⟨h₁, h₂⟩
  have hgaugeA (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ (S.readGauge w z x : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := by
    by_cases hx : x ∈ S.A.readSites ∩ S.ℓ.support
    · exact (hwa y hy x).congr (.of_forall fun z ↦ (congrArg Units.val (cutRot_of_mem hx : S.readGauge w z x = w z x)).symm)
    · exact (analyticAt_const (v := (1 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ (congrArg Units.val (ite_eq_right hx : S.readGauge w z x = 1)).symm)
  have hgaugeR : ∀ᶠ r : ℝ in 𝓝 0, ∀ x, S.readGauge w r x ∈ G.carrier := hwr.mono fun r hr ↦ cutRot_mem hr
  have hha (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (i : ℕ) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun q ↦ h q i μ x) (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) := by
    by_cases hb : (1 ≤ i ∧ i ≤ n) ∧ (μ, x) ∈ S.t.1.readBonds S.A.readSites i
    · have hu : AnalyticAt ℂ (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (S.readGauge w q.2 x : Matrix (Fin N) (Fin N) ℂ)) (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) :=
        AnalyticAt.comp_of_eq (g := fun z : ℂ ↦ (S.readGauge w z x : Matrix (Fin N) (Fin N) ℂ)) (f := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I)) (hgaugeA y hy x) analyticAt_snd rfl
      refine ((hu.mul ((hH i μ x hb).1 y hy).1).mul hu.val_units_inv).congr (.of_forall fun q ↦ ?_)
      exact ((hdef q i μ x).trans (ite_eq_left hb)).symm
    · exact (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun q ↦ ((hdef q i μ x).trans (ite_eq_right hb)).symm)
  have hreal : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), (∀ i μ x, h (pieceParameterLine q.1 q.2, q.2) i μ x ∈ G.lie) ∧ ∀ i μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i →
      h (pieceParameterLine q.1 q.2, q.2) i μ x = Ad (S.readGauge w q.2 x) (S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) i μ x) := by
    have h₁ : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), ∀ i ∈ Finset.Icc 1 n, ∀ μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i → H i μ x (pieceParameterLine q.1 q.2, q.2) ∈ G.lie ∧ H i μ x (pieceParameterLine q.1 q.2, q.2) = S.readField (Wp q.2) (η q.2) q.2 ((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)) i μ x :=
      (eventually_all_finset _).2 fun i hi ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ by
        by_cases hb : (μ, x) ∈ S.t.1.readBonds S.A.readSites i
        · exact (hH i μ x ⟨Finset.mem_Icc.1 hi, hb⟩).2.mono fun q hq _ ↦ hq
        · exact .of_forall fun q k ↦ (hb k).elim
    have h₂ : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℝ in 𝓝 (S.s, 0), ∀ x, S.readGauge w q.2 x ∈ G.carrier := (continuousAt_snd (p := (S.s, (0 : ℝ)))).eventually hgaugeR
    filter_upwards [h₁, h₂] with q k₁ k₂
    refine ⟨fun i μ x ↦ ?_, fun i μ x hb ↦ ?_⟩
    · rw [hdef]
      split_ifs with hb
      · exact GaugeGroup.Ad_mem_lie (k₂ x) (k₁ i (Finset.mem_Icc.2 hb.1) μ x hb.2).1
      · exact G.zero_mem_lie
    · rw [hdef, ite_eq_left ⟨hidx hb, hb⟩, (k₁ i (Finset.mem_Icc.2 (hidx hb)) μ x hb).2]
  refine ⟨h, hha, fun i hi q μ x ↦ (hdef q i μ x).trans (ite_eq_right fun hb ↦ absurd hb.1.2 (not_le.2 hi)), hreal, fun y hy ↦ ?_⟩
  -- the line of the parameters
  have hline (z₀ : ℂ) : ContinuousAt (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (pieceParameterLine q.1 q.2, q.2)) (S.s, z₀) := by
    have hc : Continuous fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (pieceParameterLine q.1 q.2, q.2) := by
      refine Continuous.prodMk (continuous_pi fun j ↦ continuous_pi fun b ↦ ?_) continuous_snd
      change Continuous fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ ((q.1 j b).re : ℂ) + ((q.1 j b).im : ℂ) * q.2
      fun_prop
    exact hc.continuousAt
  have hfield : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I), ∀ i ∈ Finset.Icc 1 n, ∀ μ x, (μ, x) ∈ S.t.1.readBonds S.A.readSites i →
      h (pieceParameterLine q.1 q.2, q.2) i μ x ∈ G.lieC ∧ ‖h (pieceParameterLine q.1 q.2, q.2) i μ x‖ < S.Φ.c.boundaryFieldRadius i * (1 + 2⁻¹ ^ (n - i)) / 2 :=
    (eventually_all_finset _).2 fun i hi ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ by
      by_cases hb : (μ, x) ∈ S.t.1.readBonds S.A.readSites i
      swap
      · exact .of_forall fun q k ↦ (hb k).elim
      have hb' : (1 ≤ i ∧ i ≤ n) ∧ (μ, x) ∈ S.t.1.readBonds S.A.readSites i := ⟨Finset.mem_Icc.1 hi, hb⟩
      have k₁ : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I), h (pieceParameterLine q.1 q.2, q.2) i μ x ∈ G.lieC :=
        eventually_mem_lieC_line (G := G) hG (F := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ h (pieceParameterLine q.1 q.2, q.2) i μ x) (e₀ := S.s) (fun y' hy' ↦ by
          refine ((hline _).eventually (hha y' hy' i μ x).eventually_analyticAt).mono fun q hq ↦ ?_
          have k : AnalyticAt ℂ (fun z : ℂ ↦ (pieceParameterLine q.1 z, z)) q.2 := (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun b ↦ analyticAt_pieceParameterLine q.1 q.2 j b).prod analyticAt_id
          exact AnalyticAt.comp_of_eq (g := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ h q i μ x) (f := fun z : ℂ ↦ (pieceParameterLine q.1 z, z)) (x := q.2) hq k rfl)
          (hreal.mono fun q hq ↦ GaugeGroup.lie_subset_lieC (hq.1 i μ x)) y hy
      have k₂ : ContinuousAt (fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ h (pieceParameterLine q.1 q.2, q.2) i μ x) (S.s, (y : ℂ) * Complex.I) :=
        ContinuousAt.comp_of_eq (g := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ h q i μ x) (f := fun q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ (pieceParameterLine q.1 q.2, q.2)) (x := (S.s, (y : ℂ) * Complex.I)) (hha y hy i μ x).continuousAt (hline _) rfl
      have k₃ : ‖h (pieceParameterLine S.s ((y : ℂ) * Complex.I), (y : ℂ) * Complex.I) i μ x‖ < S.Φ.c.boundaryFieldRadius i * (1 + 2⁻¹ ^ (n - i)) / 2 := by
        rw [hdef, ite_eq_left hb']
        exact ((hH i μ x hb').1 y hy).2
      filter_upwards [k₁, k₂.norm.eventually_lt continuousAt_const k₃] with q h₁ h₂ _
      exact ⟨h₁, h₂⟩
  have hrot' : ∀ᶠ q : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I), _ := (continuousAt_snd (p := (S.s, (y : ℂ) * Complex.I))).eventually (hrot hthird g η hg w hwa hwr hw y hy)
  filter_upwards [hfield, hrot'] with q k₁ k₂ j X _ hsup
  exact S.isReadRotation_of_bounds (fun i ↦ (hθ i).1) hD hsup k₂ k₁

end CoreLean.WilsonLoop

end
